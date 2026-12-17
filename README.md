# Horizon

Formalização em Lean, com hipóteses explícitas, das condições sob as quais operadores do "interior" de um buraco negro (modelados como um subespaço de código) podem ser reconstruídos a partir da radiação externa. Inclui modelos numéricos e uma camada empírica delimitada com honestidade.

- Plano de pesquisa: [`PLANO_DE_PESQUISA.md`](PLANO_DE_PESQUISA.md)

## Licença, autoria e como citar

* **Código** (Lean, Python): Apache-2.0 — [`LICENSE`](LICENSE). **Documentação, texto matemático e figuras**: CC BY 4.0 — [`LICENSE-DOCS`](LICENSE-DOCS). Avisos e atribuição: [`NOTICE`](NOTICE).
* **Autor:** Gabryel Lima da Silva ([@Gabryel-lima](https://github.com/Gabryel-lima)). **ORCID:** [0009-0000-9495-7177](https://orcid.org/0009-0000-9495-7177).
* **Como citar:** use [`CITATION.cff`](CITATION.cff) (o GitHub mostra o botão "Cite this repository").
* Parte do código e do texto foi produzida com assistência de IA (Claude, Anthropic), sob direção e revisão do autor.

## Estrutura

```text
Horizon/                     biblioteca Lean (o que entra no build)
  Basic.lean                 teste de fumaça (Mathlib + Kronecker), sem sorry
  Codes/KroneckerIdentidade.lean  Lema 0 — A ⊗ 1 = 1 ⊗ B (provado, sem sorry)
  Exercises/                 exercícios com roteiro; FORA do build da biblioteca
experiments/semiclassical/   ordens de grandeza e tempo de Page (exemplars.py, page_time.py)
experiments/page_curve/      curva de Page: Haar vs. fórmula exata (+ figura)
experiments/hayden_preskill/ recuperação do diário: I(Ref : D R_early) vs. radiação coletada
docs/MATEMATICA.md           guia completo da matemática (para estudar)
docs/NARRATIVA.md          versão sem fórmulas: narrativa, glossário, o que se pode/não se pode dizer
docs/figuras/                figuras do relatório (make figures)
docs/auditoria_physlib.md    auditoria do Physlib (M0)
docs/anexo_geometria_interior.md  proposta fora do fio: geometria do interior × reconstrução (mapa de compatibilidade)
Horizon/Quantum/             traço parcial, canais, recuperação exata (sem sorry)
experiments/petz_numerics/   espelho numérico da construção de recuperação; código [[5,1,3]]; H17–H51, H64
experiments/bh_sim/          simulador leve (§7.57–7.63): circuito local com T, SYK pequeno, evaporação passo a passo, radiação antiga, lei de escala; `bh_run.py`, `bh_scale.py`, `results/`
Horizon/Codes/Stabilizer*.lean, HP*.lean   H17 em Lean: códigos de estabilizador e HP–Clifford (§6.25–6.32)
tests/                       testes Python (pytest)
```

## Ambiente

Versões fixadas: Lean `v4.36.0`, Mathlib `v4.36.0` (ver `lean-toolchain`, `lakefile.toml`, `lake-manifest.json`).

### Lean

```bash
# 1. instalar elan (gerenciador de versões do Lean), uma vez
curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none

# 2. no diretório do projeto
lake exe cache get     # baixa a Mathlib pré-compilada (sem isso, horas de compilação)
lake build             # compila a biblioteca Horizon
```

Para trabalhar de verdade, use o VS Code com a extensão **Lean 4**: ela mostra o estado da prova (o "goal") a cada linha, que é onde se aprende.

Verificar um arquivo isolado (por exemplo, um exercício):

```bash
lake env lean Horizon/Exercises/KroneckerIdentidade.lean
```

Auditar axiomas: um teorema completo depende só de `propext`, `Classical.choice` e `Quot.sound`. Se aparecer `sorryAx`, a prova não terminou.

```lean
import Horizon
#print axioms Horizon.kron_one_eq_one_kron
```

### Python

```bash
python3 -m venv .venv
.venv/bin/pip install -r requirements.txt
.venv/bin/python -m pytest -q
.venv/bin/python experiments/semiclassical/exemplars.py
.venv/bin/python experiments/page_curve/page_curve.py     # gera page_curve.png
(cd experiments/semiclassical && ../../.venv/bin/python page_time.py)
.venv/bin/python experiments/hayden_preskill/hayden_preskill.py --k 1 --nb 5
make bh-data  NBS="3 4 5" TAUS="10" N=20 OUT=data/bh_sim/h59.json   # evaporação passo a passo (JSON + PNG, barra de progresso)
make bh-scale N=16 OUT=data/bh_sim/scale.json                       # lei de escala de 1-F_e(d) (SYK n=7,8)
make bh-plot KIND=scale-parcial JSON=data/bh_sim/scale_n10.json.parcial.jsonl  # gráfico da rodada n=10 INCOMPLETA (aviso no próprio PNG)
# ambos aceitam WORKERS=4 THREADS=1 DEVICE=cpu|gpu|auto PLOT=0;  GPU: make gpu-setup (CuPy) e make bh-bench (CPU x GPU)
```

## Convenções

- Sem `axiom` novo. Resultados difíceis ainda não provados entram como hipóteses nomeadas.
- `sorry` só em `Horizon/Exercises/` ou em enunciados marcados como `THEOREM-alvo`.
- Etiquetas epistêmicas (`FACT`, `THEOREM`, `CONJECTURE`, `MODEL`, `SPECULATION`): ver seção 3 do plano.
