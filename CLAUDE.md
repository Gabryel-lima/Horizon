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

## Documentação sempre sincronizada (regra)

- **Toda mudança** (Lean, Python, figuras, Makefile, dados, decisões) atualiza **na mesma mudança** todos os documentos que a mencionam, nunca só um: `docs/MATEMATICA.md` (incl. índice da §9), `docs/VALIDACAO.md` / `docs/validacao_resultados.md`, `docs/NARRATIVA.md`, `docs/GUIA_DE_LEITURA.md`, `PLANO_DE_PESQUISA.md`, `README.md` e comentários/cabeçalhos dos arquivos tocados.
- Antes de terminar, **procure referências cruzadas** (`grep` pelo nome do lema/hipótese/alvo do Makefile/arquivo) e confira que números, nomes, contagens (ex.: nº de lemas, hipóteses H##, casos testados), comandos `make` e caminhos de figuras batem em todos os lugares. Link quebrado, número divergente ou item faltando no índice conta como erro.
- Se algo foi propositalmente deixado desatualizado, diga isso explicitamente na resposta; não deixe divergência silenciosa.

## Matemática em LaTeX/Markdown e visualização (regra)

Toda expressão, equação, tabela, bloco de código ou diagrama escrito nos `.md` (e em qualquer saída que o usuário leia, inclusive no **celular**, onde o renderizador do GitHub/MathJax é mais frágil) precisa **renderizar de verdade**, não apenas "parecer certo no fonte". Escrever a fórmula não basta: **teste**.

- **Sintaxe segura (renderiza em GitHub, VSCode e celular):**
  - Inline: `$...$` sem espaço logo após a abertura nem antes do fechamento. Em bloco: `$$` em linhas próprias, com linha em branco antes e depois.
  - Em **tabelas Markdown**, nunca use `|` dentro de math (use `\vert`, `\mid` ou `\lVert…\rVert`) nem `\\`; mantenha as fórmulas curtas. Fórmula longa vai fora da tabela.
  - `_` e `*` em math que o Markdown possa interpretar como itálico: envolva em `$…$` corretamente; fora de math, escape (`\_`). Evite `\_` dentro de `$…$`.
  - Evite macros/ambientes que o MathJax do GitHub não suporta (`\newcommand` próprio, `\usepackage`, `\DeclareMathOperator`, `\label/\ref/\eqref`, `\tag` em excesso, `\text{}` com acentos/`$`). Use apenas LaTeX padrão (`\mathrm`, `\operatorname`, `\mathbb`, `\mathcal`, `\begin{aligned}`, `\begin{cases}`, `\begin{pmatrix}`).
  - Equações largas: quebre com `\begin{aligned} … \\ … \end{aligned}`; nenhuma linha deve estourar a largura de uma tela de celular (~60 caracteres de math visível por linha, como regra prática).
  - Chaves e delimitadores balanceados (`\left`/`\right`, `{}`); sem `$` solto no texto (escreva `\$`).
  - Blocos de código com a linguagem marcada (```` ```lean ````, ```` ```python ````, ```` ```text ````); diagramas só em formatos que o renderizador aceita (ex.: ```` ```mermaid ````), senão ASCII dentro de bloco de código.
- **Teste obrigatório antes de dar por concluído** (sempre que uma fórmula/tabela/diagrama for criada ou alterada):
  1. **Verificação automática:** rode um verificador de LaTeX sobre os trechos novos/alterados (ex.: compilar cada expressão com KaTeX/`latex2mathml`/`matplotlib.mathtext` ou `pandoc`; delimitadores balanceados, sem `|` em tabela, sem macro não suportada). Se o projeto ainda não tiver um script para isso, crie um em `experiments/` ou `tests/` (com teste `pytest`) e passe a usá-lo; faça-o varrer **todos** os `.md` de `docs/`, `README.md` e `PLANO_DE_PESQUISA.md`.
  2. **Verificação visual:** renderize de fato (HTML via `pandoc --mathml`/KaTeX, ou imagem via matplotlib) e **abra a imagem/preview e olhe**; para o problema de celular, confira também numa largura estreita (~360 px). O verificador acha erro de sintaxe, não quebra de layout.
  3. Se algo não renderizar ou estourar a largura, **corrija o fonte** (reescreva, quebre em `aligned`, tire da tabela); não contorne o verificador.
- **Gráficos e figuras:** além da regra de `save_fig`, todo texto matemático em figura usa `mathtext` válido (`$\alpha$`, não Unicode ambíguo), tamanho de fonte legível em tela pequena (≥ 8 pt no tamanho final) e **nenhum** rótulo/legenda cortado nas bordas. Abra a imagem gerada e confira, inclusive reduzida a ~360 px de largura.
- Ao final, diga na resposta **o que foi testado e como** (comando e resultado) e o que não foi possível testar.

## Python: pacotes (regra)

- **Todo diretório com módulos Python** (`experiments/*`, `tests/`, e qualquer novo) **tem um `__init__.py`**, mesmo vazio ou só com docstring. Sem ele o linter/Pylance reclama de import não resolvido e perde a tipagem do que é importado. Ao criar um diretório novo com `.py`, crie o `__init__.py` na mesma mudança.
- Os scripts continuam funcionando como antes (`python experiments/x/y.py`, imports por `sys.path.insert`); o `__init__.py` só informa o pacote às ferramentas.

## Fluxo

1. Implementar/provar em Lean (Sonnet).
2. Compilar e corrigir os erros.
3. Conferir axiomas (`#print axioms`) quando o resultado for um teorema principal.
4. Revisão de matemática pelo Opus, se necessário (ver acima).

## Git

- Trabalhar direto no checkout local; não criar worktree nem branch isolada sem pedido.
- Não dar push sem o usuário pedir.
