# Anexo (fora do fio): geometria do interior, núcleo tipo de Sitter e informação

> **Status:** registro de uma proposta externa ao roteiro, **não** uma linha de pesquisa. Decisão de 2026-12-17: fica em `PLANO_DE_PESQUISA.md` §22.5 ("fora do fio"). Nada aqui é `THEOREM`, e nenhum arquivo Lean ou Python depende deste texto.

## 1. Origem

Nota técnica do autor, datada de 2026-12-17: *"Geometria do interior, expansão tipo de Sitter e reconstrução quântica da informação"*. Ela propõe investigar se um colapso gravitacional pode produzir um interior regular e dinâmico (núcleo de curvatura finita tipo de Sitter, eventualmente com fase de expansão) cujos graus de liberdade participem da codificação da informação que caiu no buraco negro. A nota já se apresenta como mapa de hipóteses, não como resultado. Este anexo a compara com o que o Horizon tem.

## 2. Mapa de compatibilidade

Os itens da nota, numerados H1–H6 no original, aparecem aqui como **G1–G6** ("G" de geometria) para não colidir com as hipóteses H## do Horizon (por exemplo, as H1–H3 do tempo de Page, `MATEMATICA.md` §7.3–7.4). Nenhum G# entra no registro de hipóteses do projeto.

Legenda da última coluna: **estabelecido** (segue de teoria testada ou da literatura citada), **compatível, não demonstrado**, **conjectural**, **fora do fio** (não responde à pergunta da §22.1 do plano: *quais operadores do interior são reconstruíveis a partir de $R$, sob que condição sobre $E$, com que custo*).

| Item | Ideia | Classificação |
|---|---|---|
| §2.1–2.2 | Schwarzschild: $r=0$ em tempo próprio finito | estabelecido; fora do fio |
| G1 | volume interno cresce | estabelecido; ponte só via Linha B (§3.3), conjectural |
| G2, G3 | núcleo de Sitter; expansão interna | modelo/hipótese; fora do fio |
| G4 | matéria vira fonte tipo vácuo | especulação; fora do fio |
| G5, §5.4 | unitariedade; isometria $V$ | já é a hipótese de partida do Horizon |
| G6 | *bounce* cosmológico | especulação; fora do fio |
| §7 | buracos negros e energia escura | sem consenso; fora do fio |

Notas: G5 corresponde a $V^\dagger V=\mathbb 1$ (§1 do plano) e a `experiments/hayden_preskill`; nada novo. G2–G4 e G6 são relatividade geral clássica, para a qual o projeto não tem infraestrutura.

## 3. Diagnóstico

### 3.1 Erro de tipos na ponte geometria → informação

O Teorema 1 (`reconstruction_iff_blind`, `MATEMATICA.md` §6) diz que a reconstrução de operadores depende **só** da isometria $V:\mathbb C^l\to\mathbb C^r\otimes\mathbb C^e$ e da divisão entre $R$ e $E$. Uma métrica não é um $V$. Sem um mapa explícito "geometria $\to$ $V$" (hoje só existe em modelos controlados: gravidade JT com ilhas, redes de tensores), a frase "o núcleo regular preserva a informação" **não tem enunciado** no Horizon: não é verdadeira nem falsa. É o mesmo tipo de erro que a v0.1 do plano cometia ao mapear um estado em um operador (§0 do plano, item 1).

Consequência: duas geometrias interiores diferentes que levassem ao mesmo $V$ seriam **indistinguíveis** para o teorema. Qualquer ligação com a reconstrução tem de passar por uma diferença em $V$ (ou na cegueira de $E$).

### 3.2 Inconsistência interna da nota (núcleos regulares)

A nota cita, para Reissner–Nordström e Kerr, a instabilidade do horizonte interno (inflação de massa), mas propõe o modelo de Hayward como referência sem observar que ele também tem horizonte interno. Carballo-Rubio, Di Filippo, Liberati, Pacilio e Visser (2018) argumentam que o núcleo regular desses modelos é exponencialmente instável a perturbações num tempo finito. Leitura (inferência, não verificada aqui em detalhe): um buraco negro regular com superfície aprisionada só escapa do teorema de singularidade de Penrose perdendo a hiperbolicidade global, o que vem associado ao horizonte interno. Regularidade e instabilidade têm, portanto, a mesma origem. O próprio critério de estabilidade da nota (§10, item 4) atinge o benchmark escolhido.

### 3.3 A única ponte com o roteiro atual: complexidade

O volume das hipersuperfícies máximas, que cresce linearmente no tempo, é a quantidade da conjectura **complexidade = volume** (Stanford–Susskind, 2014): a complexidade computacional do estado seria proporcional a esse volume. A Linha B do plano (§22.4) mede o **custo do decodificador**. A relação entre as duas é `CONJECTURE` (sem enunciado nos modelos finitos do projeto) e fica como leitura relacionada da Linha B, não como marco.

## 4. Critério para entrar no roteiro

Só abrir uma linha a partir desta nota quando houver um enunciado `CONJECTURE` que:

1. produza um $V$ (ou família de $V$) a partir de uma geometria interior explícita; e
2. preveja uma diferença **calculável** na cegueira de $E$ (ou no custo do decodificador) em relação ao modelo de referência sem núcleo regular.

Sem isso, vale a regra anti-deriva (§22.6 do plano).

## 5. Estudo à parte (opcional, sem prazo)

> **Natureza:** estudo pessoal de relatividade geral clássica. **Não** é linha do Horizon: não gera hipótese H##, nem Lean, nem figura do projeto. Se for feito, o lugar natural é um repositório próprio, para não diluir o Horizon. Ritmo livre; não há ordem de entrega.

Objetivo: obter a **linha de base clássica** que a nota pede (suas Etapas 1, 2 e 4) e que é pré-requisito para qualquer discussão séria de G1–G3. Cada passo termina em algo conferível.

1. **E1, Schwarzschild.** Coordenadas regulares no horizonte (Eddington–Finkelstein); queda radial até $r=0$. *Terminou quando:* o tempo próprio do horizonte a $r=0$ é no máximo $\pi M$ (em $G=c=1$; atingido na queda radial a partir do repouso no horizonte), sempre finito, e o invariante de Kretschmann $48M^2/r^6$ diverge.
2. **E2, Hayward.** Métrica $f(r)=1-2Mr^2/(r^3+2M\ell^2)$; achar os horizontes e o tensor energia-momento efetivo; testar as condições de energia. *Terminou quando:*
   - há dois horizontes só se $M\ge 3\sqrt3\,\ell/4$ (de $r^3-2Mr^2+2M\ell^2=0$, cujo mínimo está em $r=4M/3$);
   - perto de $r=0$, $f\approx 1-r^2/\ell^2$;
   - com $m(r)$ da §2.4 da nota, $\rho=-p_r=m'/(4\pi r^2)$ (conferir);
   - sabe dizer **qual** condição de energia é violada e onde.
3. **E3, volume de Christodoulou–Rovelli.** Reproduzir numericamente o crescimento linear em $v$. *Terminou quando:* o coeficiente assintótico sai $\propto M^2$ (a nota cita $3\sqrt3\,\pi M^2 v$; **conferir no artigo**, não verificado aqui).
4. **E4, opcional e difícil.** Versão dinâmica (Vaidya generalizada) e reprodução de um resultado dos artigos de Vertogradov. *Terminou quando:* a reprodução é independente. Se não sair, registrar onde travou.

Ferramentas sugeridas: SymPy (tensores, invariantes) e NumPy/SciPy (geodésicas, integrais). O Mathlib não tem, até onde sei, geometria lorentziana utilizável (**não verificado**); portanto sem Lean.

**Ponto de contato com o Horizon.** Se um dia o estudo chegar a um $V$ obtido de uma geometria (critério da §4), ele volta ao fio como `CONJECTURE`. Até lá, os dois ficam em paralelo.

**Pergunta para cada passo (antes de abrir a resposta):** que parte do resultado depende da escolha de coordenadas ou de fatias, e que parte é invariante? É exatamente a confusão que a nota evita ao separar "volume de uma fatia" de "tempo próprio de um observador".

## 6. Referências conferidas (2026-12-17)

Conferidas por busca (arXiv, editoras, INSPIRE); as derivações **não** foram verificadas.

- D. Christodoulou, C. Rovelli, *How big is a black hole?*, Phys. Rev. D 91 (2015) 064046, arXiv:1411.2854.
- R. Carballo-Rubio, F. Di Filippo, S. Liberati, C. Pacilio, M. Visser, *On the viability of regular black holes*, JHEP 07 (2018) 023, arXiv:1805.02675.
- D. Stanford, L. Susskind, *Complexity and shock wave geometries*, Phys. Rev. D 90 (2014) 126007, arXiv:1406.2678.
- V. Vertogradov, *Gravitational collapse and formation of regular black holes: Dymnikova, Hayward, and beyond*, Eur. Phys. J. C (2025), doi:10.1140/epjc/s10052-025-14583-2, arXiv:2504.19292.
- V. Vertogradov, Zh. Kuznetsova, Y. Shi, *Regular black hole formation and gamma-ray burst from matter conversion*, Eur. Phys. J. C (2026), doi:10.1140/epjc/s10052-026-16452-y, arXiv:2607.16590.
- Kudryavcev, Ling, Vertogradov, *Exact dynamical regular black holes from generalized polytropic matter*, arXiv:2602.10768. **Não verificado:** a referência da revista (o DOI da nota não foi confirmado).
- K. S. Croker et al., *A strong cosmologically coupled mass growth solution in linearized general relativity*, arXiv:2609.38303. **Não verificado:** a aceitação e o DOI citados na nota.
- D. Farrah et al., *Observational evidence for cosmological coupling of black holes…*, ApJL 944 (2023) L31, doi:10.3847/2041-8213/acb704 (citada de memória, não reconferida).
