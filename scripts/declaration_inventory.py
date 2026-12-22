"""Comparison of three lists of declarations, by name.

Usage: lake env lean scripts/EnvironmentInventory.lean | python3 scripts/declaration_inventory.py [--write]
Reads the public declarations of the compiled environment from standard input and compares them with AxiomAudit.lean
and with the names annotated in the paper.  With --write, AxiomAudit.lean is regenerated from the environment first.
"""
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LIB = "CausalStochastic"


def main():
    pairs = re.findall(r"^DECL (\S+) (\S+)$", sys.stdin.read(), re.M)
    env = {name for _, name in pairs}
    audit_file = ROOT / "AxiomAudit.lean"
    if "--write" in sys.argv:
        lines = [f"import {LIB}\n"]
        for mod in re.findall(rf"^import ({LIB}\.\w+)", (ROOT / f"{LIB}.lean").read_text(), re.M):
            text = (ROOT / (mod.replace(".", "/") + ".lean")).read_text()
            names = [n for m, n in pairs if m == mod]
            names.sort(key=lambda n: re.search(rf"\b{re.escape(n[len(LIB) + 1:])}(?![\w.'])", text).start())
            lines.append(f"\n-- {mod.split('.')[-1]} ({len(names)} declarations)\n")
            lines += [f"#print axioms {n}\n" for n in names]
        audit_file.write_text("".join(lines))
    audited = re.findall(r"^#print axioms (\S+)", audit_file.read_text(), re.M)
    paper = "\n".join(p.read_text() for p in (ROOT / "paper").glob("*.tex"))
    cited = {f"{LIB}.{n}" for n in re.findall(r"\\lean\{([^}#]+)\}", paper)}
    print("environment:", len(env), "audit:", len(audited), "paper:", len(cited))
    print("environment and audit differ:", sorted(env ^ set(audited)))
    print("environment and paper differ:", sorted(env ^ cited))
    ok = env and env == set(audited) == cited and len(audited) == len(env)
    print("EQUAL" if ok else "DIFFERENT")
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
