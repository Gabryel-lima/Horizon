# Guia de leitura do Horizon

> Sem formação em física? Comece por [`NARRATIVA.md`](NARRATIVA.md) (narrativa sem fórmulas, glossário e resumo de uma frase por seção do `MATEMATICA.md`).

Mapa para estudar o projeto **na ordem certa**. A fonte de verdade é [`MATEMATICA.md`](MATEMATICA.md) (cada resultado com enunciado, legenda, prova e leitura física, e o índice na seção 9); este guia só diz **o que ler primeiro, de que depende, e o que ainda não é teorema**.

## 0. Etiquetas (leia antes de tudo)

| Etiqueta | Significa |
|---|---|
| `THEOREM` | provado em Lean, sem `sorry`/axioma novo (`#print axioms` = `propext`, `Classical.choice`, `Quot.sound`) |
| `MODEL` | cálculo numérico em Python; **sucesso numérico não é prova** |
| `PENDENTE` | enunciado conhecido, não formalizado |

Regra de ouro: um resultado de Lean vale **exatamente o enunciado formalizado** (hipóteses incluídas). Cada seção de `MATEMATICA.md` termina com **Limitações**; leia-as antes de citar.

## 1. Trilha mínima (o "Teorema 1")

Ideia: o interior é um **código quântico** $V:\mathbb C^l\to\mathbb C^r\otimes\mathbb C^e$ (isometria); $R$ = radiação, $E$ = o resto. Três afirmações equivalentes:

1. recuperação exata do interior a partir de $R$ por um canal;
2. o **complemento é cego**: $\mathcal N^c(\rho)=\mathrm{Tr}(\rho)\,\omega$ ($E$ não aprende nada);
3. todo operador do interior tem uma **reconstrução** em $R$.

Ordem de leitura: **§0–§5** (preliminares, traço parcial, canais) → **§6.1–§6.4** (2⇒1: construção de Kraus) → **§6.5** (1⇒2) → **§6.6** (2⇒3). IDs: PT, CH, BL, RC, CV, RO. Arquivos: `Quantum/{PartialTrace,Channels,Recovery,RecoveryConverse,Reconstruction}.lean`.

## 2. Camadas seguintes (cada uma depende da trilha mínima)

| Tema | Seção | O que ganha | Depende de |
|---|---|---|---|
| Mapa de Petz (P1–P4) | §6.8 | recuperador **CPTP** explícito, exato nos códigos cegos | Teorema 1 |
| Unicidade e Harlow | §6.9–§6.10 | a reconstrução é única módulo imagem; forma de estrutura (isometria parcial) | Teorema 1 |
| Código $[[5,1,3]]$ | §6.11 | instância concreta: cego para cauda de 1–2 qubits, não para 3 | Teorema 1 |
| KL aproximado (HS) | §6.12 | cegueira $\varepsilon$ ⇔ Knill–Laflamme $\varepsilon$ (qualquer $\omega$) | BL |
| Evaporação discreta | §6.13 | complemento evolui por Kraus; cegueira persiste; linha do tempo do $[[5,1,3]]$ | Teorema 1, FQ |
| Recuperação aproximada (dual, HS) | §6.14 | $\lVert\mathcal N^\dagger\mathcal N-\tau\,\mathrm{id}\rVert\lesssim\varepsilon$; **não** é canal (DR7) | AK, RC |
| Norma de traço dual e recuperação em traço | §6.16–§6.17 | $\lVert A\rVert_1\le\sqrt n\lVert A\rVert_F$; recuperação do dual em traço com fator $\sqrt{\lvert L\rvert}$ (não é $O(\sqrt\varepsilon)$ nem CPTP) | §6.14 |
| Fidelidade de emaranhamento: produto, desfasamento, apagamento | §6.19 | $F_e(\Phi\otimes\Psi)=F_eF_e$; desfasamento em $m$ setores $F_e=1/m$; apagamento $1/l^2$; $\le1$ | §6.14 |
| Códigos de estabilizador / HP–Clifford: $F_e=1/\lvert S\rvert$ (Petz), ótimo, circuitos $H,S,$CNOT | §6.25–§6.32 | $F_e=1/\lvert S\rvert$ exato, ótimo entre recuperações TP, para toda `StabIso` (Lean) | §6.8, §6.19 |
| Cegueira aproximada sob emissão | §6.15 | $\varepsilon$-cego $\Rightarrow$ $\lvert E\rvert\varepsilon$-cego após 1 passo (2 passos: $\lvert E'\rvert\lvert E\rvert\varepsilon$); cota frouxa | §6.13, AK |
| Teorema 1 em dados (`fig11`) | §7.65 | vê $\varepsilon$, $1-F_e$ e o resíduo de reconstrução no mesmo gráfico; $\varepsilon=0$ exato, $\varepsilon>0$ só numérico | Teorema 1, §6.12 |
| Subálgebras (A0, A1) | §6.33 | reconstruível $\Rightarrow$ comuta com o que $E$ vê; código de cópia clássica separa subálgebra de álgebra inteira | Teorema 1 |

## 3. Experimentos numéricos (`MODEL`), §7

| Seção | Pergunta | Resultado em uma linha |
|---|---|---|
| 7.1 | curva de Page (Haar) | sobe até $d_R\approx d_B$ e desce; fórmula de Page sobreposta |
| 7.2 | Hayden–Preskill (Haar, Clifford) | pouco mais de $k$ qubits de radiação decodificam o diário; Clifford: cada Pauli lógico é recuperado ou perdido por inteiro |
| 7.3–7.4 | escalas de Hawking, tempo de Page | $t_P\approx0{,}57\,t_{\rm evap}$ sob H1–H3 (parâmetro $\eta$ do modelo) |
| 7.5–7.6 | Petz e $[[5,1,3]]$ | $F_e=1$ onde o complemento é cego |
| 7.7–7.8 | $\varepsilon_{\rm HS}$ de Haar | $\approx1{,}2\,\lvert R\rvert^{-1/2}$ ($\lvert L\rvert=2$), satura em $\lvert E\rvert$; cresce com $\sqrt{\lvert L\rvert}$ |
| 7.9 | Petz vs. dual | Petz é 2–3× mais preciso e é CPTP |
| 7.10 | $\delta/\varepsilon^2$ | $\approx0{,}1$–$0{,}3$, sem crescer com $\lvert L\rvert$ (observação) |
| 7.11–7.13 | passo de emissão: $\varepsilon'/\varepsilon$, norma em traço nulo, Haar vs. pior caso | Haar: $\varepsilon'/\varepsilon\approx0{,}75\ll\lvert E\rvert$; pior caso numérico $\approx\sqrt{\lvert E\rvert/2}$, fortemente não-unital |
| 7.14–7.21 | saturação, código saturante, $\varepsilon_1$ (traço), dual em traço, CPTP, $\varepsilon_1$ de Haar, $\delta/\varepsilon^2$, traço nulo $\lvert E\rvert\le9$ | cegueira HS pequena não implica cegueira em traço; $\varepsilon_1\sim\lvert R\rvert^{-1/2}$ em Haar |
| 7.29–7.48 | **Códigos aproximados e recuperação ótima** (H18–H43): cota $\Lambda_{bb}\le F$ para toda recuperação (papel), $F_e$ ótima como fidelidade com o complementar, Petz ótimo no canal de Pauli, folga de $B$, muitas refutações | **leia a §7.47 primeiro** (tabela de tipos e lista de refutadas); nada aqui é Lean |
| 7.22–7.27 | **Hayden–Preskill como código**: Haar vs. Clifford, estabilizadores no tableau, decodificação de Petz, $k=2$, síntese | Clifford: $\varepsilon_1\in\{0,1\}$ e $1-F_e=1-1/\lvert S\rvert$ (teorema em Lean, §6.25–6.32); Haar: erro de Petz depende de $d$, **não** de $n_B$; ver a tabela de tipos da §7.27 |

## 4. O que **não** está provado (lista honesta)

* **Recuperação CPTP em norma de traço com $O(\sqrt\varepsilon)$** (há um completamento CPTP condicional e fraco do dual, §6.18, que **nem recupera códigos exatos** com $\omega$ não plano; o canal exato continua sendo Petz, §6.8) (Uhlmann/KSW; o que **há** é só a cota do dual CP em traço, §6.17, e a norma de traço dual, §6.16; $\varepsilon$-cego $\Rightarrow$ recuperação $O(\sqrt\varepsilon)$ **não**): o Mathlib não tem norma de traço, fidelidade nem SVD matricial (ver [`auditoria_mathlib_fase2.md`](auditoria_mathlib_fase2.md)).
* **Recuperador CPTP aproximado com cota**: só há mapa CP (dual); Petz aproximado exige perturbar $\mathcal N(\sigma)^{-1/2}$ (precisa de gap espectral).
* **$\delta\sim\varepsilon^2$** (termo linear de DR6) é observação em Haar, não teorema.
* **Constante justa em `approxBlind_step`**: provado $\min(\lvert E\rvert,\sqrt{\lvert R'\rvert})$ (§6.15); numericamente o pior caso é $\approx\sqrt{\lvert E\rvert/2}$ (§7.12, ajuste a 5 pontos) e o caso Haar $<1$ (§7.11); a cota em vários passos cresce geometricamente.
* **Evaporação em vários passos** (indução geral de `blind_step`/`approxBlind_step`; só 1 e 2 passos estão provados) e instanciação de ET3 para os 5 cortes com casts de tipo.
* **Forma de Harlow com $U$ unitária** (§6.10): falsa em geral, pendente sob $\lvert L\rvert$ divide $\lvert R\rvert$; todos os $E$ com $\lvert E\rvert\le2$ no $[[5,1,3]]$ por simetria; distância $d=3$ em Lean.
* **P5/P6** (caso de igualdade da DPI, Lieb): ver [`auditoria_physlib.md`](auditoria_physlib.md); entrariam como hipóteses nomeadas, nunca `axiom`.
* ~~$1-F_e=1-1/\lvert S\rvert$ (Hayden–Preskill com estabilizadores) é conjectura~~ **provado em Lean** (§6.25–§6.32): vale para `StabIso` (qualquer Clifford/circuito $H,S,$CNOT), ótimo entre recuperações TP, **só com entrada $\sigma\propto\mathbb 1$**. Para $\sigma$ genérico: simetria de Pauli e prova da cota $F_e\le B(V)$ **só no papel** (§7.55–§7.56), fórmula para $S$ abeliano e H49 no modelo (§7.64); $S$ não abeliano sem fórmula.
* **Simulador (§7.57–§7.63):** evidência numérica, $n\le8$ qubits; sem prova; cota justa fora de Clifford **não existe** (o produto das fidelidades aproxima bem, mas não é cota).
* **Subálgebras e custo do decodificador:** de subálgebras só existem em Lean a ida e um exemplo (§6.33); a volta e a medida de custo ainda não; o roteiro (marcos A0–A4 e B0–B2, com riscos e critérios de refutação) está em [`PLANO_DE_PESQUISA.md`](../PLANO_DE_PESQUISA.md) §22.
* **Geometria do interior** (núcleo regular tipo de Sitter, expansão interna): fora do fio; o Teorema 1 depende só de $V$, e não há mapa geometria $\to V$. Ver [`anexo_geometria_interior.md`](anexo_geometria_interior.md).
* Nada aqui diz que um buraco negro **real** é uma isometria de Haar ou que o decodificador é eficiente (Harlow–Hayden).

## 4b. Validação com dados

Ver [`VALIDACAO.md`](VALIDACAO.md) (registro de teoremas vs. hipóteses, o que refuta cada uma e a lista de dados pendentes) e `make validate`.

## 5. Como verificar

`make lean-cache` (Mathlib pré-compilado) → `make check FILE=<arquivo>` (um por vez) → `lake build` → `.venv/bin/python -m pytest -q tests` → `make figures`. Imports mínimos nas provas (nunca `import Mathlib`).

## 6. Exercícios sugeridos (para estudar, não para o repositório)

1. Reproduza à mão $\mathcal N^\dagger\mathcal N=\tau\,\mathrm{id}$ no caso exato (§6.14, DR3) a partir de $K_p^\dagger K_q=\omega_{qp}\mathbb 1$.
2. Mostre que $\mathrm{Tr}\,\mathcal N^\dagger(X)=\mathrm{Tr}(\mathcal N(\mathbb 1)X)$ e deduza por que o dual não é, em geral, um canal (DR7).
3. No $[[5,1,3]]$, por que cortar 3 qubits para $E$ destrói a cegueira? (use `five_tail3_not_blind` e o argumento de distância).
4. Prove que, se $\mathcal N^c$ é $\varepsilon$-cego em HS, então $\lVert D_{KL}(E_{ab})\rVert_F\le\varepsilon$ (§6.12, e uso em §6.14).
5. (§6.15/§7.12) Para $\lvert E\rvert=2$, mostre que um canal CPTP $\Phi:M_2\to M_2$ não expande a norma HS de matrizes hermitianas de traço nulo. Dica: representação de Bloch, $\Phi\leftrightarrow(T,\vec t)$; o deslocamento $\vec t$ não afeta a parte de traço nulo.
