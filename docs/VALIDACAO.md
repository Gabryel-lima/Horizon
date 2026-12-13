# Validação das hipóteses com dados (roteiro)

Este documento prepara a etapa de **validação com dados**: separa o que já é **teorema** (formalizado em Lean; os testes numéricos só conferem o enunciado/implementação) do que é **hipótese** (precisa de dados e pode ser refutada). Reprodução: `make validate` (grava [`validacao_resultados.md`](validacao_resultados.md)); sementes fixas; N declarado.

**Regra de leitura.** Um FAIL em **T** = bug (de enunciado ou de implementação). Um FAIL em **H** = hipótese refutada **ou** N insuficiente. Passar não prova nada: só falhar informa.

## 1. Registro

| id | afirmação | status | onde | como refutar |
|---|---|---|---|---|
| T1 | $\lVert\tau^{-1}\mathcal N^\dagger\mathcal N-\mathrm{id}\rVert_{HS}\le(2S\varepsilon+\lvert E\rvert^2\varepsilon^2)/\tau$ | **teorema** (`dual_recovery_approx`, §6.14) | `t_dual_hs` | qualquer $V$ com erro/cota $>1$ ⇒ bug |
| T2 | $\lVert\tau^{-1}\mathcal N^\dagger\mathcal N(\rho)-\rho\rVert_1\le\tau^{-1}\sqrt{\lvert L\rvert}(2\varepsilon\lVert\omega\rVert_F+\lvert L\rvert^2\varepsilon^2)\lVert\rho\rVert_F$ | **teorema** (`dual_recovery_trace`, §6.17) | `t_dual_trace` | idem |
| T3 | $\varepsilon'\le\min(\lvert E\rvert,\sqrt{\lvert R'\rvert})\,\varepsilon$ por passo de emissão | **teorema** (`approxBlind_step`, `approxBlind_step_sqrt`, §6.15) | `t_step` | idem |
| T4 | $\lVert A\rVert_1\le\sqrt n\lVert A\rVert_F$ | **teorema** (`traceNorm_le_sqrt_card_mul_hsNorm`, §6.16) | `t_tn4` | idem |
| T5 | recuperação por **canal CPTP** em traço, condicional em $\mathbb 1-cQ\succeq0$ (com $c=1/\lambda_{\max}(Q)$ a hipótese vale sempre) | **teorema** (`approx_recovery_cptp_trace`, §6.18) | `t_cptp` | erro/cota $>1$ ⇒ bug |
| H1 | $\varepsilon_{\rm HS}(\text{Haar})\approx1{,}2\lvert R\rvert^{-1/2}$ ($\lvert L\rvert=2$) | observação numérica (§7.7) | `h_scaling` | inclinação $\ne-0{,}5$ com N grande |
| H2 | $\delta/\varepsilon^2=O(1)$ (termo linear de DR6 é de 2ª ordem) | **conjectura**, sem prova (§6.14, §7.10) | `h_delta` | $\delta/\varepsilon^2$ crescendo com $\lvert R\rvert$ ou $\lvert L\rvert$ |
| H3 | $\sup_U\lVert\Phi_U\rvert_{\rm tl}\rVert=\sqrt{\lfloor\lvert E\rvert^2/2\rfloor/\lvert E\rvert}$ | **conjectura** ajustada a $\lvert E\rvert\le6$ (§7.12); coincide em $\lvert E\rvert=7,8$ e fica $9\times10^{-4}$ abaixo em $9$ (inconclusivo, §7.21) | `h_traceless` | $\lvert E\rvert\ge7$ fora da fórmula |
| H5 | $c=\tau^{-1}$ **não** é admissível em Haar: $\lambda_{\max}(\mathcal N(\mathbb 1))>\tau$ (resultado negativo, §7.18) | observação numérica | `h_cptp_hyp` | $\lambda_{\max}/\tau\le1$ em Haar com $\lvert R\rvert$ grande |
| H6 | $\varepsilon_1$ (norma de **traço**) de Haar cai como $\lvert R\rvert^{-1/2}$ para $\lvert E\rvert\le8$ (critério fixado **antes** de rodar: inclinação log–log em $[-0{,}65,-0{,}35]$; refutada se $>-0{,}25$) | observação numérica, **limite inferior** de $\varepsilon_1$ (§7.19) | `h_trace_scaling` | inclinação $>-0{,}25$ ou $\varepsilon_1$ estagnando em $\lvert R\rvert$ crescente |
| H7 | Hayden–Preskill como código ($k=1$, $n_B=3$): em Haar $\varepsilon_1$ concentrado; em Clifford **bimodal** em $\{0,1\}$ (critério fixado depois de uma rodada exploratória; confirmada em semente nova) | observação numérica, cota inferior (§7.22) | `h_clifford_bimodal` | Clifford com desvio $\le$ Haar ou sem amostras perto de 0 |
| H8 | HP Clifford ($n=4$, $d=2$): $\varepsilon_1\in\{0,1\}$ em toda profundidade; $f_0\ge0{,}9$ para depth $\le8$ e patamar em $[0{,}7;0{,}9]$ para depth $\ge32$ (critério depois de rodada exploratória; testado com semente nova) | observação numérica, cota inferior (§7.23) | `h_depth_plateau` | valor em $(0{,}05;0{,}95)$ ou $f_0$ fora das faixas |
| H9 | HP Clifford, $k=1,d=2$: vazamento profundo = contagem exata uniforme ($n=4$) e em $[0{,}16;0{,}20]$ para $n_B\in[3,48]$ | numérico (tableau $\mathbb F_2$), §7.24 | `h_stab_independence` | $>3\sigma$ da contagem exata ou tendência em $n_B$ |
| H10 | $t^*(n)$ com inclinação em $[0{,}8;1{,}5]$ | numérico, portas todos-com-todos | `h_scrambling_slope` | inclinação fora |
| H11 | patamar $\le(4^k-1)4^{-d}$ (cota da união) para $k=1,2,3$ | numérico | `h_union_bound` | patamar $>$ cota $+3\sigma$ |
| H12 | HP Haar: $\varepsilon_{\rm HS}\propto2^{-n_B/2}$ (razão por $n_B$ em $[0{,}55;0{,}9]$) | numérico (§7.25) | `h_haar_nb` | razão fora |
| H13 | HP Haar: $1-F_e\propto1/\lvert R\rvert$ | **REFUTADA** (razão $\approx1{,}0$) | — | — |
| H14 | HP Haar: $1-F_e$ depende de $d$, não de $n_B$ ($n_B\ge3$, razão em $\pm25\%$); **formulada depois de H13**, testada em semente nova | numérico (§7.25) | `h_haar_nb` | razão fora de $\pm25\%$ |
| H15 | Clifford $k=2$: $1-F_e(\text{Petz})=1-1/\lvert S\rvert$ ($S$ = subgrupo lógico que vaza), exato a $10^{-8}$ | numérico, **conjectura** (§7.26) | `t_petz_subgroup_k2` | qualquer amostra fora de $10^{-8}$ |
| H16 | HP Haar $k=2$: $1-F_e$ independe de $n_B$ ($\pm25\%$) e $\varepsilon_{\rm HS}$ razão em $[0{,}55;0{,}9]$ | numérico (§7.26) | `h_haar_nb_k2` | fora dos critérios |
| H17 | Clifford ($k=1,2$): $\mathrm{PTM}(\mathrm{Petz}\circ\mathcal N)=\operatorname{diag}(\mathbf 1[P\in S^\perp])$ — **implica H15** via $F_e=\frac1{4^k}\sum\Lambda_{aa}$ e SD2 (Lean) | numérico, **conjectura** (§7.28) | `t_ptm_commutant` | qualquer entrada do PTM fora de $10^{-8}$ |
| H18 | $\Lambda_{bb}(\mathrm{Petz}\circ\mathcal N)\le F(\sigma_+,\sigma_-)$ (fidelidade dos estados do ambiente) para $P_b$ anticomutando com $P_a$, $k=1$, códigos aproximados | numérico, **conjectura** (§7.29): 0 violações em 1944 pares; satura em Clifford. A “refutação” do PR #61 era um bug (corrigido) | `h_env_fidelity_bound` | qualquer violação $>10^{-9}$ |
| H20 | $\lVert\Lambda(|+\rangle\langle-|)\rVert_1\le F(\sigma_+,\sigma_-)$ para toda recuperação $\mathcal R$ ($k=1$); implica H18 (§7.29) | dedução no papel revisada pelo Opus (§7.30) + numérico (960+960, 0 violações); não Lean | `h_direct_term_any_recovery` | violação $>10^{-9}$ |
| H21 | $F_e(\mathrm{Petz}\circ\mathcal N)\le\frac14(1+\sum_b\min_{a\perp b}F_a)$ ($k=1$), consequência de H20 | dedução no papel + numérico (§7.31): 0 violações, saturada em Clifford, folga máx 0,032 (Haar, só $d=2$; $d=1$: ≈0,12, ver H22) | `h_fe_bound` | $F_e-B>10^{-9}$ |
| H22 | folga $B-F_e(\mathrm{Petz})$ em Haar ($k=1$, $d=1,2$) estabiliza em $n_B$: $\lvert$folga(5)−folga(3)$\rvert<0{,}02$ | numérico (§7.32): 0,009 ($d=1$), 0,005 ($d=2$); não refutada; correção do 0,032 de H21 (só $d=2$) | `h_fe_gap_nb` | diferença $\ge0{,}02$ |
| H23 | folga $B-F_e(\mathrm{Petz})$ por $d$ ($k=1$, $n_B=3$, Haar): $<0{,}05$ em $d=0,3$ e máxima em $d=1$ | numérico (§7.33): 0,000; 0,118; 0,018; 0,002; não refutada; só 4 valores de $d$ | `h_fe_gap_d` | folga($d{=}0$) ou ($d{=}3$) $\ge0{,}05$, ou pico fora de $d=1$ |
| H24 | Haar $k=1$, $n_B=3$, $d=1$: $F_e$(ótimo, LB)$-F_e$(Petz)$<0{,}03$ (B frouxa, não Petz subótimo) | numérico (§7.34): 0,0006 (máx 0,0012); inícios aleatórios concordam à 5ª casa; não é prova de otimalidade global | `h_optimal_recovery` | ótimo$-$Petz $>0{,}06$ |
| H25 | ótimo$-$Petz $\propto c^2$, $c=\lVert[\sigma_+,\sigma_-]\rVert$ (HP, $k=1$) | **refutada**: $c\equiv0$ (σ₊+σ₋=(2/\|E\|)1 no modelo HP) com gap positivo; erro meu de formulação (§7.35) | `test_h25_*` | inclinação log–log fora de [1,5; 2,5] |
| H27 | ótimo$-$Petz monotonicamente crescente com $q$ (dispersão espectral de $\sigma_+$), HP $k=1$ | **refutada** (§7.36): Spearman $-0{,}69$ em 100 códigos; relação não monótona e dependente de $d$ | `test_h27_*` (limites de $q$) | $\rho\le0{,}7$ |
| H28 | ótimo$-$Petz $\propto(\lvert R\rvert/\lvert E\rvert)^{-\gamma}$, $\gamma\in[3{,}5;4{,}5]$, independente de $n_B$ (**formulada após ver 1 código/ponto**) | **refutada** (§7.37): $R^2=0{,}895$, por pontos $\lvert E\rvert=2$ de gap 0 que eu não excluí no critério; sem eles, queda ~2,5 e ~2,1 décadas/d, independente de $n_B$ | — | $\gamma$ fora, $R^2<0{,}95$, ou $\lvert\gamma_4-\gamma_3\rvert\ge0{,}5$ |
| H29 | Haar **$k=1$ (só; ver H30)**, $\lvert E\rvert=2$: Petz exatamente ótimo (gap $<10^{-12}$) | numérico, **conjectura** (§7.37): 24 códigos, gap $\le2\times10^{-15}$; controle $\lvert E\rvert=4$: $\ge5{,}9\times10^{-7}$; sem explicação | `h_petz_optimal_env2` | gap $\ge10^{-12}$ com $\lvert E\rvert=2$ |
| H30 | Haar: Petz exatamente ótimo se $\lvert E\rvert\le\lvert L\rvert$ ($k=2$: $\lvert E\rvert=2,4$) | **refutada** (§7.38): $\lvert E\rvert=4$: gap $10^{-4}$–$10^{-6}$; $\lvert E\rvert=2$: $10^{-8}$–$10^{-12}$, real (estável de 300 a 6000 iterações). H29 vale só para $k=1$ | `test_h30_*` | gap $\ge10^{-10}$ com $\lvert E\rvert\le\lvert L\rvert$ |
| H31 | $k=1$, $\lvert E\rvert=2$: Petz ótimo no código com complemento de Pauli $V_p$ ($p\in\Delta^3$) | numérico (§7.39): 104 $p$, gap $\le1{,}3\times10^{-15}$; **dedução no papel** em §7.40 ($F_e=\frac14(\sum\sqrt{p_j})^2$ = ótimo por simetria + identidade (B)), revisada pelo Opus; (B) citada de memória, não conferida | `h_pauli_family` | gap $\ge10^{-10}$ |
| H32 | $k=1$, $\lvert E\rvert=2$ HP Haar tem o mesmo $F_e$(Petz) que $V_p$ ($p$ dos valores singulares com sinal de $M$) | numérico (§7.39): 20 códigos, diferença $2\times10^{-15}$; a redução de papel (1)–(4) não foi revisada pelo Opus | `h_pauli_family` | diferença $\ge10^{-8}$ ou $p<-10^{-10}$ |
| H33 | $F_e$(Petz) $=F(J_c,\frac{\mathbb 1}{l}\otimes\mathcal N^c(\frac{\mathbb 1}{l}))^2$ | **refutada** (§7.40): diferença até $5{,}3\times10^{-3}$ em Haar $\lvert E\rvert=8$; vale só em casos simétricos | `test_h33_*` | diferença $>10^{-8}$ |
| H34 | $F_e$ ótima $=\max_\omega F(J_c,\frac{\mathbb 1}{l}\otimes\omega)^2$ (tipo Bény–Oreshkov) | numérico (§7.40): 21 códigos $k=1,2$, $\max\lvert\Delta\rvert=7\times10^{-9}$ + esboço por Uhlmann (Opus); referência não conferida | `h_opt_fidelity_identity` | diferença $>10^{-6}$ |
| H35 | $g_1=F^2(\omega^*)-F^2(\sigma_E)\propto\delta^p$, $p\in[1{,}8;2{,}2]$, entre códigos (Haar $d=1$ e Clifford perturbado) | **refutadas** (§7.41): $p=1{,}68$ e $1{,}66$; **diagnóstico pós-hoc:** dentro de um código a escala em $t$ é $1{,}97$–$1{,}99$; a curvatura varia entre códigos | `test_h35_*` (escala local, Petz entre os dois) | $p$ fora de $[1{,}8;2{,}2]$ |
| H4 | cegueira em HS pequena **não** implica cegueira em traço | demonstrado por **contraexemplo** (cálculo no papel + §7.15–7.16) | `h_trace_vs_hs` | (contraexemplo; é um fato) |

## 2. O que ainda precisa de dados (ordem de prioridade)

1. **Escala de $\varepsilon_1$ (traço) em Haar com $\lvert E\rvert$ grande** (§7.16 só tem $\lvert E\rvert=2$): testa a condição de Page $\lvert R\rvert\gg\lvert E\rvert\lvert L\rvert$ em norma de traço. *Falsifica H1 como critério de recuperação se $\varepsilon_1$ não cai como $\varepsilon_{\rm HS}$.*
2. **H2 com $\lvert E\rvert>2$ e $\lvert L\rvert>4$**, $N\ge30$ (hoje $N=8$, barras 30–110%).
3. **H3 para $\lvert E\rvert=7,8$** e $\lvert R'\rvert\ne\lvert E'\rvert$ com mais reinícios.
4. ~~Dados de circuito (Hayden–Preskill Clifford vs Haar)~~ — feito para $k=1,n_B=3$ (H7, §7.22). Profundidade finita em $n=4$: H8 (§7.23). Feito: tableau $\mathbb F_2$ até $n=65$, $k\le3$ (H9–H11, §7.24). Feito: HP Haar até $n=6$ e erro de decodificação por Petz (H12–H14, §7.25). Feito: $k=2$ na fórmula $1-1/\lvert S\rvert$ (H15–H16, §7.26). Derivação de H15 a partir de H17 + dualidade simplética (§7.28, §6.20). Pendente: $k\ge3$, prova de H17 (Petz = projeção no comutante), $n_B>5$ em Haar (custo), derivação da fórmula de decodificação explícito.
5. **Dados externos/reais** (quando houver): simuladores ruidosos ou hardware (M8 do plano) — o roteiro acima é o ponto de entrada; trocar `haar_isometry` pelo canal medido.

## 3. Itens teóricos ainda abertos (não são validáveis com dados)

* Cota $O(\sqrt\varepsilon)$ em norma de traço por **canal CPTP** (Uhlmann/KSW): falta fidelidade/Uhlmann no Mathlib. Hoje há (i) o dual CP em traço (§6.17) e (ii) um **canal CPTP condicional** com taxa lenta (§6.18, completamento do dual). Nenhum dos dois é $O(\sqrt\varepsilon)$; Petz aproximado (gap espectral) seria o caminho com boa taxa.
* (Definitude de `traceNorm` já provada: é norma.) Faltam: $\lVert A\rVert_1=\sum\sigma_i$, $\lVert A\rVert_F\le\lVert A\rVert_1$, Hölder, caso retangular.
* Petz aproximado (gap espectral), propagação em vários passos sem crescimento geométrico, extensão a subálgebras/dependência de estado.
* Nada aqui afirma que um buraco negro real seja uma isometria de Haar nem que o decodificador seja eficiente.

## 4. Encerramento de escopo (decisão do autor)

A formalização é declarada **concluída no escopo atual**: fase 1 (recuperação exata e em Hilbert–Schmidt), norma de traço dual (é uma norma), recuperação em traço pelo dual CP e canal CPTP condicional (§6.18), com validação numérica pronta (`make validate`). O que **não** está nesse escopo e fica como trabalho futuro, sem apoio hoje no Mathlib: cota $O(\sqrt\varepsilon)$ por canal CPTP (Uhlmann/KSW, Petz aproximado com gap espectral), $\lVert A\rVert_F\le\lVert A\rVert_1$ e Hölder (exigem decomposição polar/SVD), caso retangular da norma de traço, propagação em vários passos sem crescimento geométrico. O completamento CPTP do §6.18 é **fraco** (não recupera códigos exatos com $\omega$ não plano); o canal exato continua sendo o de Petz (§6.8).
