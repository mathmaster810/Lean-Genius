# Lean Genius

Lean 4 / Mathlib に特化した証明探索AIの研究プロジェクト。

最初の目標は Lean の実機検証環境を確立すること。Lean 4.19.0 と Mathlib v4.19.0 を導入し、正しい証明3件と偽命題・sorry・独自公理の拒否3件を検査する。検証が完了するまで実機稼働を確認済みとしない。

この公開リポジトリには秘密情報や個人の質問履歴を置かない。

## 実数不等式の補題探索

通常の証明探索（prover/experiment.py の enhanced）でも、対象の命題にこの探索を適用する。証明が見つからなければ既存の戦略に進む。単独実行するときは、信頼できる Lean 命題を1つ書いたファイルを入力する。

```sh
python3 prover/product_certificate.py statement.txt --project lean-project --output proof-output
```

例は `∀ (x : ℝ), 2 ≤ x → x ≤ 5 → x^2 + 10 ≤ 7*x`。仮定の差、変数の平方、非負定数から積の候補を構成し、目的の多項式が最大2候補の正の有理数係数結合になるかを係数比較で判定する。探索は積の因子3個、候補160個まで。成功時には元の命題で Lean を2回起動し、公理監査を通過した証明を返す。既存の Mathlib プロジェクトと lake が必要。

`python3 prover/check_products.py --project lean-project --output product-results` は同じ例題・Lean 制限で nlinarith 単独と補題つきの結果を記録する。これは開発用の回帰試験。ChatGPT と比較する場合は、両者から隠した新しい命題を先に固定し、同じ Mathlib・時間・試行数・補題利用条件で機械検証済み解答の件数を測る。
