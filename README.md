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

同じ入口で、有理数係数の平方完成も探索する。目的の多項式を単項式の対称行列に表し、有理数で消去して重み付きの平方和を取り出す。係数を再展開して恒等式を確認し、Lean の sq_nonneg から独立に再生する。定数項を含む二次式と、一部の高次多項式（最大8次、基底16項）が対象。高次で選んだ行列の分解が失敗しても、元の不等式が偽とは判定しない。

## リーマン予想・ナビエ–ストークスの混合学習

[RHの形式化](https://github.com/leanprover-community/riemann-hypothesis/tree/38dc5337b9244e83d252781133df8c4871f7d0f4) と [NavierStokesAndEulerのNavierStokesディレクトリ](https://github.com/openai/NavierStokesAndEuler/tree/f9e8bc5b38b6e212696e8a30e3e91517af887bbd/NavierStokes) から、既存10分類に該当する証明の最初のタクティクを抽出。公開コードの構文からの教師あり学習で、引数付き simp なども同じ分類とする。ファイル分割、正規化後の同一命題を除外。宣言の構文抽出は近似で、類似命題や依存関係の重なりはありうる。

既存の証明探索をこの重みで使うには prover/experiment.py の --checkpoint に state/joint/checkpoint.json を指定する。汎用モデルは従来通り state/verified/checkpoint.json。再訓練には NumPy と、上記コミットをチェックアウトした2つのディレクトリが必要。

```sh
python3 training/joint_sources.py --rh /path/to/rh --ns /path/to/ns --base state/verified/checkpoint.json --probes problems/joint-probes.json --out state/joint
python3 training/check_joint_sources.py lean-project joint-results
```

後者は除外した出典ファイルから移植した6補題を Lean 4.19.0 / Mathlib で検査し、モデル順に最初に解けた候補を別プロセスで再検証する。上流全体のビルドや主定理の再証明は実施対象外。


## 未解決問題への研究用入口（2026-11-28）

ChatGPTが対象の命題をLean形式に変換し、信頼できる単一の命題だけをUTF-8ファイルに保存する（宣言、証明、独自公理は入れない）。Lean Geniusは証明探索のみを担当する。

```sh
python3 prover/solve.py --selftest
python3 prover/solve.py statement.txt --project lean-project --output research-run-001 --seconds 600
```

実行には既存のLean 4.19.0 / Mathlib v4.19.0ワークスペースが必要。セットアップは [CI](.github/workflows/research-runner.yml) を参照。出力ディレクトリは実行ごとに新規のものを指定する。混合学習と従来のチェックポイントを実行時に単一の統合モデルへ結合し、探索の深さ・ノード予算を増やす（各試行と全体に時間制限）。既存の積・平方和証明探索も使う。

`report.json` の status が `verified` の場合だけ `proof.lean` を採用する。証明は別プロセスで再検査し、許可された標準公理以外を拒否する。失敗時は各試行のLeanソースとログを残す。未発見・時間切れは偽命題の証明ではない。独自定義を要する命題や1200文字超の命題には現状対応していない。公開リポジトリや公開CIに未公開の研究内容・秘密情報を送らない。

CIが成功するまで、この入口のLean実機動作は未確認とする。既存の学習重みは保持し、この入口は重みを書き換えない。

## 統合モデル（Fusion）

従来モデルと混合学習モデルの16ユニットずつを連結し、32ユニットの単一ネットワークを構成する。出力ロジットは両者の平均とし、順位ベースの合意と各専門モデルの上位候補を残す探索を切り替える。元のチェックポイントを更新すれば次の solve.py 実行で自動的に反映される。統合モデルへの直接の追加学習は行わず、元の二つのモデルを学習してから再結合する。

```sh
python3 training/check_fusion.py
```

数値テストは重みの結合、専門家の順位の再現、候補の保全を確認する。Leanでの証明成功率が改善したことを示すものではない。
