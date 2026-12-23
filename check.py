#!/usr/bin/env python3
"""Run Langton's ant from cells.txt with nothing but the rules (standard library only).

    python3 check.py [steps]        default: 2,000,000 steps, a few seconds

This is an illustration, not the proof: the proof for all time is Langton97.lean.
"""
import re, sys

steps = int(sys.argv[1]) if len(sys.argv) > 1 else 2_000_000
cells = [tuple(map(int, line.split())) for line in open("cells.txt") if line.strip()]
assert len(cells) == len(set(cells)) == 97

# the board in the Lean file is the same one, shifted by (-18, -20)
lean = open("Langton97.lean", encoding="utf-8").read()
start = lean.index("def cells")
listed = re.findall(r"\((-?\d+), (-?\d+)\)", lean[start:lean.index("]\n", start)])
assert sorted((int(a) + 18, int(b) + 20) for a, b in listed) == sorted(cells)

black, x, y, dx, dy, turns = set(cells), 0, 0, 0, 1, bytearray()  # the ant starts at (0, 0) facing north
for _ in range(steps):
    if (x, y) in black:
        black.remove((x, y)); dx, dy = -dy, dx; turns.append(1)  # black: turn left, flip to white
    else:
        black.add((x, y)); dx, dy = dy, -dx; turns.append(0)     # white: turn right, flip to black
    x += dx; y += dy                                             # one step forward

longest = run = 0
for a, b in zip(turns, turns[104:]):
    run = run + 1 if a == b else 0
    longest = max(longest, run)
xs, ys = [p[0] for p in black], [p[1] for p in black]
print(f"initial black squares: {len(cells)} (board identical to the Lean file)")
print(f"after {steps:,} steps the black squares span {max(xs) - min(xs) + 1} x {max(ys) - min(ys) + 1}")
print(f"longest stretch of turns repeating with period 104 (a highway would go on forever): {longest}")
