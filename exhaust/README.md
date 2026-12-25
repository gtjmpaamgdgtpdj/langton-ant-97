# Every way to change a board

日本語は[下](#日本語)にあります。

[`exhaust.c`](exhaust.c) reads boards from a file, takes away some squares in every possible way, adds others in every possible way, and runs every board that comes out. The numbers in the main README ("we tried every combination") can be repeated with it. For one of them we have not finished this yet; see below the table.

**No run is stopped early.** A run ends when the ant is on the highway for good, or after 3,000,000 steps. All boards of the second kind are written to a file. So inside the given limits no spiral should be missed. This is still a computer search and not a formal proof.

```
gcc -O3 -march=native -fopenmp -o exhaust exhaust.c
./exhaust -in ten.txt -remove 1            # without any one of its squares, each board ends on the highway
./exhaust -in eight.txt -add 2 -to 20000   # a minute or two; writes the two boards with 10 squares to open.txt
```

The added squares are white squares which the ant visits for the first time inside a window of steps. The options are explained at the top of `exhaust.c`.

## The numbers in the main README

| Options | Boards tried | Not on the highway after 3,000,000 steps |
|---|---:|---|
| `-in eight.txt -add 1 -to 20000` | 4,289 | none |
| `-in eight.txt -add 2 -to 20000` | 7,954,719 | 2: the two boards with 10 squares |
| `-in ten.txt -remove 2 -add 1 -before 1500 -after 6000` | 97,951 | none |
| `-in ten.txt -remove 3 -add 1 -before 1500 -after 6000` | 241,384 | none |
| `-in ten.txt -remove 3 -add 2 -before 1500 -after 6000` | 135,084,499 | none |
| `-in others.txt -remove 1` | 45 | none |
| `-in others.txt -remove 2` | 324 | none |
| `-in others.txt -remove 3` | 1,491 | none |
| `-in others.txt -remove 2 -add 1 -to 3500` | 220,488 | none |
| `-in others.txt -remove 3 -add 1 -to 3500` | 1,015,147 | none |
| `-in others.txt -remove 3 -add 2 -to 3500` | 334,784,487 | none |
| `-in nine_north.txt -add 3 -from 1538 -to 5000 -lastto 10300` | 210,340,596 | 13: all of them among the 53 boards with 12 squares in the main README |
| `-in nine_east_south.txt -add 3 -from 1538 -to 5000` | 30,498,344 | 5: all of them among the 53 boards with 12 squares in the main README |

The slowest board on its way to the highway was `12 2 0 -2 1 2 -3 1 9 9 -2 9 4 11 -1 2 -11 3 -10 13 -2 15 -10 31 -25`; the program saw the highway at step 360,838.

**Not finished yet:** three squares added to `eight.txt`. With this program (`-in eight.txt -add 3 -to 6500 -lastto 11500`) these are about a billion boards, some hours on four cores. The number in the main README, 55 million boards, is from the faster program described at the end of this page.

The runs in the table took about 1.1 hours on four cores. With `-part 1/8`, `-part 2/8`, ... a long run can be split into shares. In the runs with `-remove`, the same board can come up in two ways; then it is counted twice.

| File | Boards |
|---|---|
| `ten.txt` | the two boards with 10 squares |
| `eight.txt` | the first eight squares of these two, in the order of the table in the main README |
| `others.txt` | the boards with 12 squares by Peiyuan Cai, 15 by "Not a chance" and a friend, and 18 by Bartosz Naskręcki |
| `nine_east_south.txt`, `nine_north.txt` | Peiyuan Cai's board without its three squares in the east and south, and without its three squares in the north |

## How we tested it

- On 8,268 boards that build a regular frame for a while, it gives the same answers as an older program that works in a different way: 6,304 reach the highway and 1,964 do not.
- In six small cases we tried *all* sets of squares inside a box, kept those whose squares the ant visits inside the window, and got exactly the boards that `exhaust` tries.
- The test for the highway is explained in the source, above the function `on_highway`. Whenever it says "highway", the ant stays on the highway for ever.

Up to version 1.2 the README had other numbers for some of these searches. They came from a faster program that gave up on boards which looked hopeless, and that left out some squares far from the centre. We repeated all of them with this program, except the one marked above as not finished. Nothing changed in the results: the same boards turned up, and no others.

## 日本語

[`exhaust.c`](exhaust.c) は、ファイルにある配置から、決めた数のマスを全部の組み合わせで外し、別のマスを全部の組み合わせで足し、できた配置を全部動かすプログラムです。はじめのページに書いた「全部の組み合わせで試した」という数は、これで数え直せます。1つだけ、まだやり直しが終わっていないものがあります（表の下に書きました）。

**途中で打ち切ることはありません。** アリが永久にハイウェイを進むと分かったときか、300万歩まで動かしたときに終わります。300万歩でもハイウェイにならなかった配置は、全部ファイルに書き出します。ですから、決めた範囲の中なら、渦の見落としは無いはずです。ただし、これは計算機での探索で、証明ではありません。

使い方は、上の英語の欄のとおりです。足すのは、決めた歩数の範囲でアリが初めて踏む白いマスです。くわしくは `exhaust.c` の先頭にあります。

| 設定 | 試した数 | 300万歩でもハイウェイにならなかったもの |
|---|---:|---|
| `-in eight.txt -add 1 -to 20000` | 4,289 | なし |
| `-in eight.txt -add 2 -to 20000` | 7,954,719 | 2個：10個の配置2つ |
| `-in ten.txt -remove 2 -add 1 -before 1500 -after 6000` | 97,951 | なし |
| `-in ten.txt -remove 3 -add 1 -before 1500 -after 6000` | 241,384 | なし |
| `-in ten.txt -remove 3 -add 2 -before 1500 -after 6000` | 135,084,499 | なし |
| `-in others.txt -remove 1` | 45 | なし |
| `-in others.txt -remove 2` | 324 | なし |
| `-in others.txt -remove 3` | 1,491 | なし |
| `-in others.txt -remove 2 -add 1 -to 3500` | 220,488 | なし |
| `-in others.txt -remove 3 -add 1 -to 3500` | 1,015,147 | なし |
| `-in others.txt -remove 3 -add 2 -to 3500` | 334,784,487 | なし |
| `-in nine_north.txt -add 3 -from 1538 -to 5000 -lastto 10300` | 210,340,596 | 13個：どれも、はじめのページの53個の中のもの |
| `-in nine_east_south.txt -add 3 -from 1538 -to 5000` | 30,498,344 | 5個：どれも、はじめのページの53個の中のもの |

ハイウェイになるのがいちばん遅かった配置は `12 2 0 -2 1 2 -3 1 9 9 -2 9 4 11 -1 2 -11 3 -10 13 -2 15 -10 31 -25` で、プログラムがハイウェイだと分かったのは360,838歩でした。

**まだ終わっていないもの：** `eight.txt` に3個を足すもの。このプログラムでは（`-in eight.txt -add 3 -to 6500 -lastto 11500`）約10億通りになり、4コアで数時間かかります。はじめのページの「5,500万通り」は、下に書いた速いプログラムの数です。

表の計算は、4コアのパソコンで、合わせて約1.1時間かかりました。`-part 1/8`、`-part 2/8` … のように書くと、長い計算を分けて動かせます。`-remove` を使うときは、同じ配置が2通りのやり方で出てくることがあり、そのときは2回数えています。

`ten.txt` は10個の配置2つ、`eight.txt` はその2つの、はじめのページの表での最初の8個、`others.txt` はPeiyuan Cai氏の12個、「Not a chance」氏とその友人の15個、Bartosz Naskręcki氏の18個の配置、`nine_east_south.txt` と `nine_north.txt` は、Cai氏の配置から、東と南の3個、北の3個を外した9個です。

確かめたこと：

- しばらく規則的に広がる配置8,268個で、しくみのちがう前のプログラムと結果が全部同じでした（ハイウェイになるもの6,304個、ならないもの1,964個）。
- 小さな場合6通りで、四角い範囲のマスの組み合わせを**全部**ためし、範囲の歩数で踏まれるものだけを残すと、`exhaust` が試す配置とぴったり同じになりました。
- ハイウェイだと決める条件の説明は、`exhaust.c` の `on_highway` の上にあります。この条件を満たせば、アリは永久にハイウェイを進みます。

1.2版までのREADMEでは、いくつかの数がちがっていました。見込みのない配置を途中で打ち切り、中心から遠いマスを一部のぞいていた、速いプログラムの数です。今回、上に「まだ終わっていない」と書いた1つをのぞいて、全部をこのプログラムでやり直しました。結果は変わりませんでした。見つかった配置は、前と同じものだけです。
