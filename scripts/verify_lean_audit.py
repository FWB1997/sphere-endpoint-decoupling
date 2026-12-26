"""
Automated repository & formal-verification audit script for sphere-endpoint-decoupling.
Checks:
  1. Lean 4.36.0 forbidden tokens across all lean/**/*.lean files
  2. Live `lake build` (0 errors, 0 warnings) + `#print axioms` strictly in [propext, Classical.choice, Quot.sound]
     (skipped when --static-only is passed)
  3. Pure-ASCII pdfLaTeX safety (ord(c) <= 127), balanced braces/environments, and 100% label/ref/cite/bibitem closure
  4. Markdown hygiene (zero accidental bare half-width tilde strikethroughs outside code spans/blocks)
  5. Zero local filesystem path leaks or personal-username leaks
"""
import argparse
import os
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LEAN_DIR = ROOT / "lean"
PAPER_TEX = ROOT / "paper" / "main.tex"

FORBIDDEN_LEAN_PATTERNS = [
    r"\bsorry\b",
    r"\badmit\b",
    r"\baxiom\b",
    r"\bnative_decide\b",
    r"\bunsafe\b",
    r"\bimplemented_by\b",
    r"@\[extern",
    r"\bpartial\s+def\b",
    r"\bopaque\s+",
]

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def strip_lean_comments(text: str) -> str:
    # Remove block comments /- ... -/ (handling simple nesting) and line comments -- ...
    out = []
    i = 0
    n = len(text)
    depth = 0
    while i < n:
        if depth == 0 and text[i:i + 2] == "--":
            while i < n and text[i] != "\n":
                i += 1
        elif text[i:i + 2] == "/-":
            depth += 1
            i += 2
        elif depth > 0 and text[i:i + 2] == "-/":
            depth -= 1
            i += 2
        elif depth == 0:
            out.append(text[i])
            i += 1
        else:
            i += 1
    return "".join(out)


def iter_repo_files(exts=None):
    for dirpath, dirnames, filenames in os.walk(ROOT):
        dirnames[:] = [d for d in dirnames if d not in {".lake", ".git", "__pycache__"}]
        for fn in sorted(filenames):
            p = Path(dirpath) / fn
            if exts is None or p.suffix in exts:
                yield p


def check_lean_static():
    lean_files = sorted(p for p in iter_repo_files({".lean"}) if LEAN_DIR in p.parents)
    assert lean_files, "No .lean files found!"
    total_lines = 0
    for lf in lean_files:
        raw = lf.read_text(encoding="utf-8")
        lines = raw.splitlines()
        total_lines += len(lines)
        code = strip_lean_comments(raw)
        for pat in FORBIDDEN_LEAN_PATTERNS:
            hits = re.findall(pat, code)
            assert not hits, f"Forbidden Lean token {pat!r} in {lf.relative_to(ROOT)}: {hits}"
    print(f"[PASS] Lean static scan: {len(lean_files)} files, {total_lines} total lines, 0 forbidden tokens.")
    return lean_files, total_lines


def check_lean_live():
    print("[RUN ] Executing `lake build`...")
    res = subprocess.run(
        ["lake", "build"],
        cwd=str(LEAN_DIR),
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
    )
    combined = (res.stdout or "") + "\n" + (res.stderr or "")
    if res.returncode != 0:
        print(combined)
        raise AssertionError(f"lake build failed with code {res.returncode}")
    warn_lines = [ln for ln in combined.splitlines() if "warning:" in ln.lower()]
    assert not warn_lines, f"lake build produced warnings:\n" + "\n".join(warn_lines)
    print("[PASS] `lake build` succeeded with 0 errors and 0 warnings.")

    print("[RUN ] Executing `#print axioms` audit on SphereDecoupling.lean...")
    res2 = subprocess.run(
        ["lake", "env", "lean", "SphereDecoupling.lean"],
        cwd=str(LEAN_DIR),
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
    )
    out2 = (res2.stdout or "") + "\n" + (res2.stderr or "")
    if res2.returncode != 0:
        print(out2)
        raise AssertionError(f"lake env lean SphereDecoupling.lean failed with code {res2.returncode}")
    axiom_re = re.compile(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", flags=re.S)
    no_axiom_re = re.compile(r"'([^']+)' does not depend on any axioms")
    audited = []
    for m in axiom_re.finditer(out2):
        thm = m.group(1)
        axs = {a.strip() for a in m.group(2).split(",") if a.strip()}
        bad = axs - ALLOWED_AXIOMS
        assert not bad, f"Theorem {thm} uses disallowed axioms: {bad}"
        audited.append((thm, sorted(axs)))
    for m2 in no_axiom_re.finditer(out2):
        audited.append((m2.group(1), []))
    assert len(audited) == 53, f"Expected 53 audited theorems from #print axioms, got {len(audited)}"
    print(f"[PASS] `#print axioms` verified {len(audited)} theorems strictly within {sorted(ALLOWED_AXIOMS)}.")


def check_latex():
    assert PAPER_TEX.exists(), f"Missing {PAPER_TEX}"
    raw = PAPER_TEX.read_text(encoding="utf-8")
    non_ascii = [(i + 1, c, hex(ord(c))) for i, c in enumerate(raw) if ord(c) > 127]
    assert not non_ascii, f"Non-ASCII characters in paper/main.tex: {non_ascii[:10]}"

    # Check balanced environments
    begins = re.findall(r"\\begin\{([^}]+)\}", raw)
    ends = re.findall(r"\\end\{([^}]+)\}", raw)
    assert len(begins) == len(ends), f"Unbalanced environments: {len(begins)} begins vs {len(ends)} ends"
    stack = []
    for tok in re.finditer(r"\\(begin|end)\{([^}]+)\}", raw):
        kind, env = tok.group(1), tok.group(2)
        if kind == "begin":
            stack.append(env)
        else:
            assert stack and stack[-1] == env, f"Mismatched \\end{{{env}}} (stack top: {stack[-1] if stack else 'EMPTY'})"
            stack.pop()
    assert not stack, f"Unclosed environments: {stack}"

    # Check labels & refs (strip comments first)
    no_comm = "\n".join(re.sub(r"(?<!\\)%.*$", "", ln) for ln in raw.splitlines())
    labels = set(re.findall(r"\\label\{([^}]+)\}", no_comm))
    refs = set()
    for m in re.finditer(r"\\(?:eq|page|auto|C|c)?ref\{([^}]+)\}", no_comm):
        for k in m.group(1).split(","):
            refs.add(k.strip())
    missing_refs = refs - labels
    assert not missing_refs, f"Undefined LaTeX \\ref targets: {sorted(missing_refs)}"

    bibitems = set(re.findall(r"\\bibitem(?:\[[^\]]*\])?\{([^}]+)\}", no_comm))
    cites = set()
    for m in re.finditer(r"\\cite(?:\[[^\]]*\])*\{([^}]+)\}", no_comm):
        for k in m.group(1).split(","):
            cites.add(k.strip())
    missing_cites = cites - bibitems
    assert not missing_cites, f"Undefined LaTeX \\cite targets: {sorted(missing_cites)}"
    unused_bibs = bibitems - cites
    assert not unused_bibs, f"Unused \\bibitem entries: {sorted(unused_bibs)}"

    print(
        f"[PASS] LaTeX audit: {len(raw.splitlines())} lines, 100% pure ASCII, "
        f"{len(labels)} labels, {len(refs)} refs (0 missing), {len(bibitems)} bibitems (100% cited)."
    )


def check_markdown_and_privacy():
    md_files = list(iter_repo_files({".md"}))
    for mf in md_files:
        txt = mf.read_text(encoding="utf-8")
        # Strip fenced code blocks and inline code spans before checking bare half-width ~
        cleaned = re.sub(r"```.*?```", "", txt, flags=re.S)
        cleaned = re.sub(r"`[^`]*`", "", cleaned)
        cleaned = re.sub(r"\\~", "", cleaned)
        cleaned = re.sub(r"\$\$[^$]*\$\$", "", cleaned, flags=re.S)
        cleaned = re.sub(r"\$[^$]*\$", "", cleaned)
        if "~" in cleaned:
            raise AssertionError(f"Bare half-width '~' found in {mf.relative_to(ROOT)} (accidental strikethrough risk)")

    leak_patterns = [r"C:\\Users\\", r"f:\\AntiGravity", r"F:\\AntiGravity", r"/Users/", r"fwb45"]
    text_files = [
        p for p in iter_repo_files({".tex", ".md", ".lean", ".py", ".toml", ".yml", ".yaml", ".json"})
        if p.name != "verify_lean_audit.py"
    ]
    for tf in text_files:
        txt = tf.read_text(encoding="utf-8", errors="ignore")
        for pat in leak_patterns:
            assert not re.search(pat, txt), f"Local path / privacy leak {pat!r} in {tf.relative_to(ROOT)}"
    print(f"[PASS] Markdown & privacy audit across {len(text_files)} repository files: 0 issues.")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--static-only", action="store_true")
    args = ap.parse_args()
    check_lean_static()
    if not args.static_only:
        check_lean_live()
    check_latex()
    check_markdown_and_privacy()
    print("\nALL_REPOSITORY_AUDITS_PASSED")


if __name__ == "__main__":
    main()
