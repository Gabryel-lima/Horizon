# Auditoria: o que o Mathlib fixado oferece para a fase 2 do Knill–Laflamme aproximado

**Data:** 2026-12-14. **Mathlib:** o de `lake-manifest.json` (toolchain `v4.36.0`, commit de 2026-11-16).
**Objetivo:** decidir por onde começar a fase 2 (cegueira ε ⇒ recuperação O(√ε) em norma de traço), depois da fase 1 (§6.12) e dos experimentos de Haar (§7.7–7.8). Método: `grep`/leitura dos arquivos em `.lake/packages/mathlib` (FACT = verificado no código; o resto é inferência).

## 1. O que **existe** (FACT)

| Ferramenta | Onde | Serve para |
|---|---|---|
| Norma de Frobenius em `Matrix` | `Analysis/Matrix/Normed.lean` (`Matrix.frobeniusNormedAddCommGroup`, escopo `Matrix.Norms.Frobenius`) | já é o que `hsNorm` modela |
| Norma de operador $\ell^2$ em `Matrix` | `Analysis/CStarAlgebra/Matrix.lean` (`Matrix.instL2OpNormedAddCommGroup`, `l2_opNorm_conjTranspose_mul_self`: $\lVert A^\dagger A\rVert=\lVert A\rVert^2$) | cotas em norma de operador |
| Valores singulares de $T:E\to F$ | `Analysis/InnerProductSpace/SingularValues.lean` (`LinearMap.singularValues`, `sq_singularValues_fin`, `card_support_singularValues`, `singularValues_antitone`) | **candidato** a definir $\lVert A\rVert_1=\sum_i\sigma_i(A)$ |
| Valor absoluto $\lvert a\rvert=\sqrt{a^*a}$ em C*-álgebras | `Analysis/SpecialFunctions/ContinuousFunctionalCalculus/Abs.lean` (`CFC.abs`, `CFC.abs_mul_abs`) | forma polar / $\operatorname{Tr}\lvert A\rvert$ |
| Cálculo funcional contínuo para hermitianas, $\sqrt{\cdot}$, $(\cdot)^{r}$ | `.../Rpow`, `Analysis/Matrix/HermitianFunctionalCalculus.lean` | já usado em `PinvSqrt` (Petz) |

## 2. O que **não existe** (FACT: `grep -i "schatten|nuclear norm|trace norm|traceNorm"` e `grep -i "uhlmann|fidelity"` não acham nada)

* **Norma de traço / Schatten**: nenhuma definição, nenhuma desigualdade de Hölder, nenhuma dualidade $\lVert A\rVert_1=\sup_{\lVert U\rVert\le1}\lvert\operatorname{Tr}(UA)\rvert$.
* **Fidelidade e teorema de Uhlmann**; **distância de traço**; **norma diamante**.
* Desigualdade de Fuchs–van de Graaf, Powers–Størmer. (Na auditoria anterior, `docs/auditoria_physlib.md` §2, o Physlib lista `Fidelity.lean` e `TraceDistance.lean`; **não** reverifiquei aqui se há Uhlmann lá, e o Horizon não depende do Physlib.)

## 3. Rota mais curta (inferência, **não** testada em Lean)

1. **Definir** $\lVert A\rVert_1:=\operatorname{Re}\operatorname{Tr}\,\lvert A\rvert$ com `CFC.abs` (ou $\sum\sigma_i$ via `singularValues`). Provar: $\lVert A\rVert_1\ge0$, homogeneidade, $\lVert A\rVert_1=0\iff A=0$.
2. **Provar** $\lVert A\rVert_F\le\lVert A\rVert_1$ e $\lVert A\rVert_1\le\sqrt{\operatorname{rank}A}\,\lVert A\rVert_F$ (Cauchy–Schwarz nos valores singulares). É exatamente o fator $\sqrt d$ que a §7.8 identifica como portador da física.
3. **O passo difícil**: a desigualdade triangular de $\lVert\cdot\rVert_1$. Sai da dualidade $\lVert A\rVert_1=\max_{\lVert U\rVert_{op}\le1}\lvert\operatorname{Tr}(U^\dagger A)\rvert$, que precisa da decomposição polar/SVD de matrizes (o Mathlib tem valores singulares de aplicações lineares, mas **não** vi SVD como fatoração $A=U\Sigma W^\dagger$ de matrizes). **Esse é o gargalo real.**
4. Só então: Stinespring/Uhlmann operacional para a recuperação aproximada. Alternativa que evita Uhlmann: provar o resultado **no caso da recuperação de Petz** (já em Lean, §6.4) com erro em HS, e converter para traço com o passo 2 — perde-se $\sqrt d$, mas é um teorema próprio e honesto.

## 4. Recomendação

Começar pela **rota 4** (Petz em HS + conversão via passo 2): não precisa do passo 3 e dá um enunciado usável. Deixar a triangular em traço/Uhlmann como projeto separado, possivelmente fora do Mathlib. **Estimativa de esforço** (opinião): o passo 3 sozinho é grande (SVD matricial inexistente); a rota 4 é de tamanho comparável ao bloco de Petz.
