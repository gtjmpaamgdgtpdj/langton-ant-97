# Making a proof for a board

日本語は[下](#日本語)にあります。

[`make_proof.py`](make_proof.py) reads one board and writes a complete Lean 4 proof that the ant never settles into a highway there. The file it writes has the same theorems as `Langton97.lean`.

```
python3 make_proof.py ../ten/boards.txt 1 Langton10_1   # line 1 of the file -> Langton10_1.lean, a few seconds
ulimit -s unlimited
lean Langton10_1.lean                                   # a few minutes
```

It needs plain Python 3 and the file [`template.txt`](template.txt) next to it. A line of the board file has the number of black squares and then `x y` for each square (x to the east, y to the north). The ant starts at (0, 0) facing north.

**You do not have to trust this program.** Lean checks everything it writes. If the program makes a mistake, there is no proof. To see that a finished file is about the board you mean, read the first definitions in it (`State`, `step`, `run`, `cells`, `start`, `turn`) and the theorems. At the end Lean prints the axioms it used; they should be `propext`, `Classical.choice` and `Quot.sound`, and nothing else.

It works for boards whose walk becomes regular in the way described in the main README ("Why it never ends"). All 28 proofs in this repository (one with 97 squares, two with 10, 15 with 11 and ten with 12) can be made with it again, byte for byte. We also tried it on public boards by other people with 19, 18, 16, 15, 14 and 12 squares, and Lean accepted those proofs too. For a board that ends on the highway it says "no regular spiral found". It says the same for Benjamin Gundersen's board with 741 squares: that spiral is built from other connecting pieces, which this program does not know.

The idea of the proof follows Benjamin Gundersen's proof for 741 squares: <https://github.com/404RubberDuck/langton-ant/releases/tag/v1.0.1>.

## 日本語

[`make_proof.py`](make_proof.py) は、配置を1つ読んで、「アリがハイウェイに落ち着くことはない」というLean 4の証明ファイルを作るプログラムです。できるファイルには、`Langton97.lean` と同じ定理が入っています。使い方は、上の英語の欄のとおりです。

必要なのは、Python 3と、同じ場所に置いた [`template.txt`](template.txt) だけです。配置のファイルは、1行に1つ、黒マスの数のあとに `x y` を並べたものです（xは東、yは北が正）。アリは (0, 0) から北向きに出発します。

**このプログラムを信用する必要はありません。** 書かれたことは、全部Leanが検査します。プログラムにまちがいがあれば、証明にならないだけです。できたファイルが、思っている配置についてのものかどうかは、先頭の定義（`State`、`step`、`run`、`cells`、`start`、`turn`）と定理を読めば分かります。最後にLeanが、使った公理を表示します。`propext`、`Classical.choice`、`Quot.sound` のほかに何もなければ大丈夫です。

使えるのは、はじめのページの「なぜ終わらないのか」に書いた形で規則的になる配置です。このリポジトリの28個の証明（97個が1つ、10個が2つ、11個が15、12個が10）は、どれもこれで、1文字もちがわずに作り直せます。ほかの方が公開している19個、18個、16個、15個、14個、12個の配置でも試したところ、できた証明はどれもLeanの検査を通りました。ハイウェイになる配置では、「no regular spiral found」（規則的な渦が見つからない）と表示します。Benjamin Gundersen氏の741個の配置でも、同じ表示になります。その渦は、このプログラムが知らない、別のつなぎの部品でできているためです。

証明の考え方は、Benjamin Gundersen氏の741個の証明に従っています。
