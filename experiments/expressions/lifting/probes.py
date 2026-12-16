"""Check previously sealed output lengths through the actual entry fields."""
import sys
from pathlib import Path

root = Path(__file__).parent
rows = [
    tuple(map(int, line.strip("|").split("|")))
    for line in (root / "probes.md").read_text().splitlines()
    if line.startswith("| ") and line[2].isdigit()
]
if len(rows) != 9:
    raise ValueError("expected nine setter cases")

clients = {
    "lean": {
        "Replay": ["Registers.entry", "Registers.swapped", "Quotes.transported"],
        "Transfer": ["Quotes.entry"],
    },
    "plain": {
        "Transfer": ["Projects.P_Regs.entry_half", "Projects.P_Control.user_switched",
                     "Projects.P_Transport.entry_again", "Projects.P_Quote.entry_quote"],
    },
    "helped": {
        "Transfer": ["Projects.P_Client.entry_halve", "Registers.Tests.mutant",
                     "Projects.P_Quoted.entry_migrated", "Projects.P_Quoted.entry_quote",
                     "Projects.P_Rebuilt.entry_halve"],
    },
}
for route, modules in clients.items():
    for module, entries in modules.items():
        checks = [f"import {module}", ""]
        if module == "Replay":
            checks.insert(0, "import Control")
        for index, name in enumerate(entries):
            swapped = index == 1
            entry = entries[0] if swapped else name
            call = name if swapped else f"{entry}.execute"
            for case, (x, y, old, bad, quote) in enumerate(rows):
                count = quote if index == 3 or len(entries) == 1 else bad if swapped else old
                expected = "1" * count or "-"
                for bit in "01":
                    a, b = bit * x or "-", bit * y or "-"
                    checks.extend([
                        f"private theorem probe_{index}_{case}_{bit} :",
                        f'    (do let p ← {entry}.parse ["{a}", "{b}"]',
                        f'        pure ({entry}.display ({call} p))) = .ok "{expected}" := rfl',
                        "",
                    ])
        path = Path(sys.argv[1]) / route / f"Probe{module}.lean"
        path.write_text("\n".join(checks))
