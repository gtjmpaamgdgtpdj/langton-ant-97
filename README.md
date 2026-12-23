# Langton's ant: 97 black squares that never build a highway

[日本語](README.ja.md)

![The 97 squares, and the board after 200,000 steps](figure.png)

Langton's ant turns right on a white square and left on a black one, flips the square, and moves one step forward.
From an all-white grid it ends up building a "highway": the same 104 turns, repeated forever.
The *highway conjecture* said that this happens from every starting board with finitely many black squares.

Benjamin Gundersen disproved the conjecture in December 2026 with a board of **741** black squares [1].
This repository gives a board with **97** black squares that never builds a highway either, with a proof checked by Lean 4.

97 is the smallest proven example **we know of**. We do not claim that it is the minimum.

## What is proved

`Langton97.lean` (Lean 4, core library only) proves:

```lean
theorem never_periodic (P : Nat) (hP : 0 < P) : ¬ ∃ N, ∀ t, N ≤ t → turn (t + P) = turn t
theorem no_highway : ¬ ∃ N, ∀ t, N ≤ t → turn (t + 104) = turn t
theorem cells_count : cells.length = 97 ∧ cells.Nodup
```

`turn t` is the turn (left or right) the ant makes at step `t`. On a highway the turns repeat with period 104 from some step on.
`no_highway` says that this never happens, however long one waits, so the ant never settles into a highway.
`never_periodic` says the same for every period.

To trust the statement one has to read only the definitions `State`, `step`, `run`, `cells`, `start` and `turn` at the top of the file.
There is no `sorry`, no `native_decide` and no extra axiom: Lean reports `propext`, `Classical.choice` and `Quot.sound` only.

## Check it yourself

```
python3 check.py          # simulates the board with the bare rules, a few seconds
ulimit -s unlimited       # the proof needs a large stack
lean Langton97.lean       # checks the proof, about 5 minutes
```

The version of Lean is in `lean-toolchain` (4.33.0); no other library is needed.

`cells.txt` lists the 97 squares as `x y` (x to the east, y to the north). The ant starts at (0, 0) facing north; its own square is white.
The Lean file uses the same board shifted by (-18, -20), so there the ant starts at (-18, -20).

## Why it never ends

The ant walks around a square frame that it keeps rebuilding a little farther out.
After 25,739 steps the walk is completely regular. Two trips around the frame consist of 16 straight wall runs, made of a 32-step block, joined by fixed pieces (corners and joints).
In every next pair of trips, each run is exactly one block longer and the fixed pieces stay the same.
The proof shows that the turns at each square copy the turns at a partner square in the previous pair of trips, so if one pair of trips works, the next one works too. The first pair is checked by computation inside Lean.

## How it was found

- It began with a news story saying that a board without a highway had been found. As an experiment, I asked an AI system (Claude Opus 5.6) to find one without looking at the published answer. It found a board with 288 black squares.
- We then looked at the published 741-square board [1] and compared the two. They share the same 32-step wall block, which suggested that our board might be right.
- To be sure, we proved it in Lean 4. **The idea of the proof follows [1]**: turns copied from a partner square, and induction over the trips.
- After that we reduced 288 to 97 by simulated annealing: remove, add or move squares, run the ant backwards or forwards, and keep the boards that still enter the regular regime.
- Removing any single one of the 97 squares gives a board that does build a highway (checked by simulation), so a smaller example needs a different arrangement.
- The AI (Claude Opus 5.6) played the main role in the search, the proof, the programs and this text. The proof does not depend on trusting it: Lean checks it.

## Reference

1. B. Gundersen, *Langton's ant need not build a highway*, v1.0.1, 2026. https://github.com/404RubberDuck/langton-ant/releases/tag/v1.0.1

## License

MIT, see `LICENSE`.
