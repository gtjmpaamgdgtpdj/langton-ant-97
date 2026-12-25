# Simulates boards of Langton's ant with the bare rules only.
#   python3 check.py boards.txt        (one board per line: "number of squares  x y  x y ...")
# For each board: the box around all visited squares after 100,000, 300,000 and 1,000,000 steps,
# and whether the last 200,000 turns contain a stretch that repeats every 104 steps (the highway).
import sys

DIRS = [(0, 1), (1, 0), (0, -1), (-1, 0)]          # north, east, south, west


def run(cells, steps):
    black = set(cells)
    x = y = d = 0                                  # the ant starts at (0, 0), facing north
    x0 = x1 = y0 = y1 = 0
    turns = bytearray()
    boxes = {}
    for t in range(1, steps + 1):
        if (x, y) in black:                        # black: turn left, make it white
            black.discard((x, y))
            d = (d - 1) % 4
            turns.append(1)
        else:                                      # white: turn right, make it black
            black.add((x, y))
            d = (d + 1) % 4
            turns.append(0)
        x += DIRS[d][0]
        y += DIRS[d][1]
        x0, x1, y0, y1 = min(x0, x), max(x1, x), min(y0, y), max(y1, y)
        if t in (100000, 300000, 1000000):
            boxes[t] = (x1 - x0 + 1, y1 - y0 + 1)
    highway = any(turns[i:i + 1040] == turns[i + 104:i + 1144]
                  for i in range(steps - 200000, steps - 2000, 97))
    return boxes, highway


for line in open(sys.argv[1]):
    v = list(map(int, line.split()))
    if not v:
        continue
    cells = list(zip(v[1::2], v[2::2]))
    assert len(cells) == len(set(cells)) == v[0]
    boxes, highway = run(cells, 1000000)
    print(v[0], "squares:", *("(%d,%d)" % c for c in cells))
    print("   box after", ", ".join("%d steps: %d x %d" % (t, *b) for t, b in boxes.items()), "| highway:", highway)
