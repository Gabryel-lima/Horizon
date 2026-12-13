# Instruções do Claude para o Horizon

## Modelos

- **Modelo principal:** Sonnet. É o que se usa na maior parte do tempo: implementação, edição de arquivos, Python, documentação, etc.
- **Opus como revisor da matemática:** depois de qualquer implementação ou prova em Lean, quando necessário, chame um subagente com `model: "opus"` (ferramenta Agent) para conferir a matemática. Peça que ele verifique:
  - se o enunciado formalizado diz de fato o que o texto/artigo diz (hipóteses certas, sem `Nonempty`/`DecidableEq` sobrando ou faltando, sem enunciado trivializado);
  - se a prova está correta e não quebra em nenhum caso (casos de borda, dimensão zero, `i = j` vs `i ≠ j`, etc.);
  - se não há `sorry`, `axiom` novo ou `native_decide` escondido (conferir com `#print axioms`).
- **Quando acionar o Opus:** se o Lean compilar sem erro e a mudança for substancial (lema novo, mudança de enunciado, prova longa), ou se o compilador/linter acusar algo que o Sonnet não consegue resolver. Para ajustes triviais (renomear, formatar, `simp` a mais) não precisa.
- O Opus só **revisa e aponta problemas**; a correção é feita pelo modelo principal, a menos que o usuário peça outra coisa.

## Lean

- Toolchain: `leanprover/lean4:v4.36.0` (ver `lean-toolchain`); Mathlib fixado em `lake-manifest.json`.
- O Mathlib já vem pré-compilado com `make lean-cache` (nunca compile o Mathlib na mão: a máquina tem ~8 GB de RAM). Para compilar um arquivo: `make check FILE=<arquivo>`.
- **Imports mínimos nas provas:** nunca use `import Mathlib` (nem `public import Mathlib`) em provas, exercícios ou arquivos novos. Importe só os módulos do Mathlib que o arquivo realmente usa (ex.: `Mathlib.LinearAlgebra.Matrix.Kronecker`). `import Mathlib` mapeia milhares de `.olean` e faz a checagem levar minutos. Se faltar algo, o Lean diz o nome; ache o módulo com `grep -rl` em `.lake/packages/mathlib/Mathlib`.
- **Verificação em primeiro plano:** rode `make check` em primeiro plano, com `timeout`, um arquivo por vez. Não jogue a verificação para o background nem deixe processos Lean acumulados (o servidor do VSCode já usa memória). Se passar de ~2 min, investigue (imports, RAM) em vez de esperar.
- Antes de processos pesados ou paralelos, confira a memória (`free -g`).
- Exercícios ficam em `Horizon/Exercises/`. Mantenha o roteiro em comentário e prove cada passo como um `have`.

## Documentação da matemática (regra)

- `docs/MATEMATICA.md` explica toda a matemática do projeto (lema, expressão, legenda, prova passo a passo, leitura física). **Toda mudança em Lean ou Python que adicione lema, definição ou experimento atualiza esse documento na mesma mudança**, seguindo o modelo da seção 0.3 e o índice da seção 9. O usuário usa o documento para estudar.
- Experimentos numéricos geram figuras em `docs/figuras/` (`make figures`): eixos rotulados com símbolo, barras de erro = desvio-padrão amostral com N declarado, sementes fixas, guias visuais marcados como tal, paleta Okabe–Ito. Figura não é prova.
- **Regra das legendas e textos (obrigatória):** toda figura de matplotlib do projeto é salva com `save_fig(fig, caminho)` de `experiments/figures/figcheck.py` (nunca `fig.savefig` direto). Ele **recusa salvar** se houver (1) textos sobrepostos (ticks, rótulos de eixo, títulos, legendas, anotações), (2) legenda cobrindo ticks, (3) legenda ou anotação cobrindo dados (linhas, pontos, barras, barras de erro), (4) títulos de painéis a menos de 6 px. Ao falhar, **ajuste a figura** (não o verificador): `wspace`/`hspace` ou `constrained_layout=True`, legenda menor/`ncol`, `loc` explícito ou legenda **fora do eixo** (`bbox_to_anchor`), `ylim` com folga para a legenda, rótulos de eixo mais curtos. Depois de gerar, **abra a imagem e olhe** (o verificador pega caixas, não legibilidade). Em figuras com vários painéis, nunca deixe o rótulo de y de um painel encostar nos ticks do vizinho. Antes de adicionar um valor escrito sobre o gráfico (`ax.text`/`annotate`), confira que não cai sobre outro texto ou dado.

## Fluxo

1. Implementar/provar em Lean (Sonnet).
2. Compilar e corrigir os erros.
3. Conferir axiomas (`#print axioms`) quando o resultado for um teorema principal.
4. Revisão de matemática pelo Opus, se necessário (ver acima).

## Git

- Trabalhar direto no checkout local; não criar worktree nem branch isolada sem pedido.
- Não dar push sem o usuário pedir.
