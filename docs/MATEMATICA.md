# Horizon — guia da matemática (para estudar)

**Para quê serve este documento.** Ele explica, por extenso, toda a matemática que já está formalizada em Lean ou calculada em Python no Horizon. Para cada resultado: o enunciado em matemática, o enunciado em Lean (nome do teorema e arquivo), a prova passo a passo, e a leitura física. Pode ser lido de cima para baixo ou consultado pelo índice (seção 9).

**Regra de manutenção (vale para todo trabalho futuro).** Todo lema, definição ou experimento novo entra neste documento **na mesma mudança** em que entra no código, usando o modelo da seção 0.3. Se o código e este texto discordarem, o texto está errado e deve ser corrigido.

> **Honestidade epistêmica.** Tudo o que está aqui já é conhecido na literatura (ver a tabela da seção 3 do `PLANO_DE_PESQUISA.md`). A contribuição do projeto é a **formalização verificada** e a organização com hipóteses explícitas, não um resultado novo de física. Nada aqui prova que a radiação de Hawking de um buraco negro real permite reconstruir o interior: as seções 1–6 são matemática (relativa às hipóteses), a seção 7 é modelo numérico, e a ponte com a natureza é `MODEL`.

---

## 0. Como ler

### 0.1 Etiquetas epistêmicas

| Etiqueta | Significa |
|---|---|
| `THEOREM` | Demonstrado neste repositório em Lean. `#print axioms` mostra só `propext`, `Classical.choice`, `Quot.sound`. |
| `FACT` | Resultado estabelecido na literatura, com referência; pode ou não estar formalizado aqui. |
| `MODEL` | Simplificação física assumida (não é teorema nem dado). |
| `CONJECTURE` | Enunciado preciso, ainda não demonstrado. |
| `SPECULATION` | Sem enunciado preciso. |
| `PENDENTE` | Faz parte do plano e **ainda não** foi feito. |

### 0.2 Convenções de tipos (a "legenda" do Lean)

Em Lean, um sistema quântico de dimensão finita é um **tipo finito** (`Fintype`) cujos elementos indexam uma base. Uma matriz é uma função de pares de índices.

| Em Lean | Em matemática | Leitura |
|---|---|---|
| `l`, `r`, `e` | conjuntos de índices (bases) de $\mathcal H_L,\ \mathcal H_R,\ \mathcal H_E$ | $L$ = lógico ("interior"), $R$ = radiação acessível, $E$ = ambiente (o resto) |
| `Matrix l l ℂ` | $M_{\lvert L\rvert }(\mathbb C)$, operadores em $\mathcal H_L$ | matriz quadrada indexada por `l` |
| `Matrix (r × e) l ℂ` | matriz $(\lvert R\rvert \lvert E\rvert )\times\lvert L\rvert $ | operador $\mathcal H_L\to\mathcal H_R\otimes\mathcal H_E$ |
| `A ⊗ₖ B` | $A\otimes B$ (Kronecker) | $(A\otimes B)_{(i,a),(j,b)} = A_{ij}B_{ab}$ |
| `Aᴴ` | $A^\dagger$ (adjunta = transposta conjugada) | $(A^\dagger)_{ij}=\overline{A_{ji}}$ |
| `Aᵀ` | $A^{T}$ (transposta, sem conjugar) | |
| `1` | identidade $\mathbb 1$ | |
| `A.trace` | $\operatorname{Tr}A=\sum_i A_{ii}$ | |
| `c • A` | $cA$ (escalar vezes matriz) | |
| `Matrix.single i j c` | $c\,\lvert i\rangle\langle j\rvert $ | matriz com uma única entrada $c$ na posição $(i,j)$ |
| `Matrix.diagonal d` | $\operatorname{diag}(d)$ | |
| `A.PosSemidef` | $A\succeq0$ | hermitiana com $x^\dagger Ax\ge0$ |
| `e ⊕ r` | união disjunta dos índices | tipo soma, usado para juntar duas famílias de operadores |

### 0.3 Modelo de entrada para cada resultado

> **ID — Nome** `ETIQUETA`
> *Enunciado.* (matemática)
> *Em Lean.* `nome_do_teorema` em `arquivo.lean`
> *Prova.* (passos numerados)
> *Leitura.* (o que isso diz fisicamente / por que importa)

### 0.4 Legenda dos símbolos centrais

| Símbolo | Significado |
|---|---|
| $\mathcal H_L,\mathcal H_R,\mathcal H_E$ | espaços de Hilbert de dimensão finita (código/lógico, radiação, ambiente) |
| $V:\mathcal H_L\to\mathcal H_R\otimes\mathcal H_E$ | isometria, $V^\dagger V=\mathbb 1_L$; é "a evaporação" no modelo de código |
| $\mathcal N(\rho)=\operatorname{Tr}_E(V\rho V^\dagger)$ | canal **acessível**: o que $R$ vê de $\rho$ |
| $\mathcal N^c(\rho)=\operatorname{Tr}_R(V\rho V^\dagger)$ | canal **complementar**: o que $E$ vê |
| $\mathcal N^\dagger(A)=V^\dagger(A\otimes\mathbb 1)V$ | adjunto de Heisenberg de $\mathcal N$ (evolui observáveis, não estados) |
| $K_a$ | operadores de Kraus de $\mathcal N$: $(K_a)_{im}=V_{(i,a),m}$ |
| $\omega$ | estado do ambiente "cego" (quando existe): $\mathcal N^c(\rho)=\operatorname{Tr}(\rho)\,\omega$ |
| $\mathcal R(X)=\sum_i M_iXM_i^\dagger$ | canal de recuperação |

---

## 1. Por que modelar o "interior" como um código

`MODEL` (decisão da Fase 0, `PLANO_DE_PESQUISA.md` seção 4).

Se o interior fosse um **fator tensorial** físico, $\mathcal H_B=\mathcal H_R\otimes\mathcal H_I$, nenhum operador não trivial de $I$ poderia ser escrito com operadores de $R$ (Lema 0, seção 5). O que se faz, então, é tratar o "interior" como **graus de liberdade lógicos** $\mathcal H_L$ **codificados** em $\mathcal H_R\otimes\mathcal H_E$ por uma isometria $V$ (como num código quântico corretor de erros). A pergunta passa a ser:

> Para quais $V$ existe, para todo operador lógico $O_L$, um operador $O_R$ **só em $R$** com $O_RV=VO_L$ (e $O_R^\dagger V=VO_L^\dagger$)?

A resposta (Teorema 1, seção 6) é: **exatamente quando $E$ não consegue ver nada de $L$** (complemento cego), e nesse caso existe um canal que recupera o estado lógico a partir de $R$.

---

## 2. Fundamentos de álgebra linear usados

**F1 — Adjunto e produto.** $(AB)^\dagger=B^\dagger A^\dagger$, $(A\otimes B)^\dagger=A^\dagger\otimes B^\dagger$, $(cA)^\dagger=\bar c A^\dagger$.

**F2 — Misto do produto de Kronecker.** $(A\otimes B)(C\otimes D)=AC\otimes BD$. Em particular $(A\otimes\mathbb 1)$ e $(\mathbb 1\otimes B)$ comutam. Em Lean: `Matrix.mul_kronecker_mul`.

**F3 — Ciclicidade do traço.** $\operatorname{Tr}(AB)=\operatorname{Tr}(BA)$ (quando os dois produtos fazem sentido, mesmo com $A,B$ retangulares). Em Lean: `Matrix.trace_mul_comm`.

**F4 — Comutar com tudo ⇒ escalar.** Se $X\in M_n(\mathbb C)$ comuta com toda matriz $O$, então $X=c\,\mathbb 1$. *Prova:* comutar com a matriz-unidade $|i\rangle\langle j|$ força $X_{ii}=X_{jj}$ e $X_{ij}=0$ para $i\ne j$. Em Lean: `Matrix.mem_range_scalar_of_commute_single`.

**F5 — Um operador é determinado pelos seus "testes".** Se $\operatorname{Tr}(\rho M)=\operatorname{Tr}(\rho N)$ para todo $\rho$, então $M=N$. *Prova:* tome $\rho=|j\rangle\langle i|$; então $\operatorname{Tr}(\rho M)=M_{ij}$. Em Lean: `eq_of_trace_mul_eq`.

**F6 — Isometria.** $V^\dagger V=\mathbb 1_L$ (preserva produto interno). **Não** implica $VV^\dagger=\mathbb 1$: $VV^\dagger$ é só o projetor sobre a imagem de $V$.

**F7 — Teorema espectral.** Toda matriz hermitiana semidefinida positiva $A$ se escreve $A=U\operatorname{diag}(\lambda)U^\dagger$ com $U$ unitária ($UU^\dagger=U^\dagger U=\mathbb 1$) e $\lambda_s\ge0$ reais. `FACT` do Mathlib (`IsHermitian.spectral_theorem`).

---

## 3. Traço parcial

Arquivo: `Horizon/Quantum/PartialTrace.lean` · marco **M1** · `THEOREM`.

**Definição (traço sobre $E$).** Para $X\in M_{|R||E|}$,
$$(\operatorname{Tr}_EX)_{ij}=\sum_{a}X_{(i,a),(j,a)}\qquad(\texttt{traceE}).$$

**Definição (traço sobre $R$).**
$$(\operatorname{Tr}_RX)_{ab}=\sum_{i}X_{(i,a),(i,b)}\qquad(\texttt{traceR}).$$

*Leitura:* "esquecer" um dos subsistemas somando sobre os seus índices. $\operatorname{Tr}_E$ é o que fazemos para descrever só $R$; $\operatorname{Tr}_R$ descreve só $E$.

> **PT1 — Linearidade** `THEOREM`
> *Enunciado.* $\operatorname{Tr}_{E}(X+Y)=\operatorname{Tr}_EX+\operatorname{Tr}_EY$ e $\operatorname{Tr}_E(cX)=c\operatorname{Tr}_EX$; idem para $\operatorname{Tr}_R$.
> *Em Lean.* `traceE_add`, `traceE_smul`, `traceR_add`, `traceR_smul`.
> *Prova.* Entrada a entrada; a soma é linear.

> **PT2 — O traço parcial preserva o traço total** `THEOREM`
> *Enunciado.* $\operatorname{Tr}(\operatorname{Tr}_RX)=\operatorname{Tr}(\operatorname{Tr}_EX)=\operatorname{Tr}X$.
> *Em Lean.* `trace_traceR`, `trace_traceE`.
> *Prova.* $\operatorname{Tr}X=\sum_{i,a}X_{(i,a),(i,a)}$ e as duas somas são esta, em ordens diferentes.
> *Leitura.* Normalização: se $\rho$ tem traço 1, o estado reduzido também.

> **PT3 — Identidade central: traço parcial por "testes"** `THEOREM`
> *Enunciado.* Para $Y\in M_{|E|}$:
> $$\operatorname{Tr}\big(Y\,\operatorname{Tr}_RX\big)=\operatorname{Tr}\big((\mathbb 1_R\otimes Y)\,X\big).$$
> *Em Lean.* `trace_mul_traceR` (e a versão espelhada `trace_mul_traceE`: $\operatorname{Tr}(A\operatorname{Tr}_EX)=\operatorname{Tr}((A\otimes\mathbb 1)X)$).
> *Prova.* Desenvolver os dois lados em somas triplas sobre $(i,a,b)$:
> $\operatorname{Tr}(Y\operatorname{Tr}_RX)=\sum_{a,b}Y_{ab}\sum_iX_{(i,b),(i,a)}$ e
> $\operatorname{Tr}((\mathbb 1\otimes Y)X)=\sum_{i,a,b}(\mathbb 1\otimes Y)_{(i,a),(j,b)}X_{(j,b),(i,a)}$, onde $(\mathbb 1\otimes Y)_{(i,a),(j,b)}=\delta_{ij}Y_{ab}$ colapsa a soma em $j$. São a mesma soma com a ordem permutada (`sum3_perm`).
> *Leitura.* Esta é a definição **operacional** do traço parcial: $\operatorname{Tr}_RX$ é o único operador em $E$ que reproduz todas as médias $\langle\mathbb 1\otimes Y\rangle$. É por ela que o canal complementar se liga à condição de Knill–Laflamme (seção 4).

> **PT4 — Traço parcial de um produto** `THEOREM`
> *Enunciado.* $\operatorname{Tr}_R(A\otimes B)=\operatorname{Tr}(A)\,B$ e $\operatorname{Tr}_E(A\otimes B)=\operatorname{Tr}(B)\,A$.
> *Em Lean.* `traceR_kronecker`, `traceE_kronecker`.
> *Prova.* $\sum_iA_{ii}B_{ab}$ e $\sum_aA_{ij}B_{aa}$.

> **PT5 — Positividade** `THEOREM`
> *Enunciado.* Se $X\succeq0$ então $\operatorname{Tr}_RX\succeq0$.
> *Em Lean.* `posSemidef_traceR`, via `traceR_eq_sum_slices`.
> *Prova.* Seja $B_i:\mathcal H_E\to\mathcal H_R\otimes\mathcal H_E$, $|b\rangle\mapsto|i\rangle|b\rangle$ (`sliceR i`). Então $\operatorname{Tr}_RX=\sum_iB_i^\dagger XB_i$: a entrada $(a,b)$ de $B_i^\dagger XB_i$ é $X_{(i,a),(i,b)}$. Cada termo $B_i^\dagger XB_i$ é $\succeq0$ (conjugação preserva positividade) e soma de $\succeq0$ é $\succeq0$.
> *Leitura.* Estado reduzido de um estado é um estado (precisa de $\succeq0$ e traço 1: PT2 + PT5).

> **PT6 — Determinação** `THEOREM`
> *Enunciado.* Se $\operatorname{Tr}(YM)=\operatorname{Tr}(YN)$ para todo $Y$, então $M=N$. (É F5.)
> *Em Lean.* `eq_of_trace_mul_eq`.

---

## 4. Canais, canal complementar e "complemento cego"

Arquivo: `Horizon/Quantum/Channels.lean` · marcos **M1/M3** · `THEOREM`.

### 4.1 Definições

Seja $V:\mathbb C^{|L|}\to\mathbb C^{|R|}\otimes\mathbb C^{|E|}$ (em Lean, `V : Matrix (r × e) l ℂ`).

| Objeto | Fórmula | Lean |
|---|---|---|
| canal acessível | $\mathcal N(\rho)=\operatorname{Tr}_E(V\rho V^\dagger)$ | `chan V ρ` |
| canal complementar | $\mathcal N^c(\rho)=\operatorname{Tr}_R(V\rho V^\dagger)$ | `chanC V ρ` |
| adjunto de Heisenberg | $\mathcal N^\dagger(A)=V^\dagger(A\otimes\mathbb 1_E)V$ | `dual V A` |
| complemento cego | $\mathcal N^c(\rho)=\operatorname{Tr}(\rho)\,\omega$ para todo $\rho$ | `IsBlind V ω` |
| Knill–Laflamme (apagar $E$) | $\forall Y:\ V^\dagger(\mathbb 1_R\otimes Y)V=c(Y)\,\mathbb 1_L$ | `KnillLaflamme V` |

*Leitura de `IsBlind`:* o ambiente $E$ recebe **o mesmo estado $\omega$** não importa qual estado lógico foi codificado, isto é, **$E$ não aprende nada sobre $L$**. (O fator $\operatorname{Tr}\rho$ só mantém a linearidade.)

*Leitura de `KnillLaflamme`:* para qualquer observável $Y$ medido em $E$, o operador induzido no código, $V^\dagger(\mathbb 1\otimes Y)V$, é um **número** (múltiplo da identidade): a média de $Y$ não depende do estado lógico. É a condição clássica de Knill–Laflamme (1997), aqui na forma "$E$ é o conjunto de erros apagáveis".

### 4.2 Lemas

> **CH1 — Ciclicidade conjugada** `THEOREM`
> *Enunciado.* $\operatorname{Tr}\big(G\,V\rho V^\dagger\big)=\operatorname{Tr}\big(\rho\,V^\dagger GV\big)$.
> *Em Lean.* `trace_conj_cyc`.
> *Prova.* Ciclicidade do traço (F3) duas vezes: $\operatorname{Tr}(G\,V\rho V^\dagger)=\operatorname{Tr}(V\rho V^\dagger G)=\operatorname{Tr}(\rho V^\dagger GV)$.

> **CH2 — Canal complementar visto por observáveis de $E$** `THEOREM`
> *Enunciado.* $\operatorname{Tr}\big(Y\,\mathcal N^c(\rho)\big)=\operatorname{Tr}\big(\rho\,V^\dagger(\mathbb 1\otimes Y)V\big)$.
> *Em Lean.* `trace_mul_chanC`.
> *Prova.* PT3 com $X=V\rho V^\dagger$, depois CH1 com $G=\mathbb 1\otimes Y$.
> *Leitura.* Medir $Y$ no ambiente equivale a medir o observável $V^\dagger(\mathbb 1\otimes Y)V$ no código. **É a ponte entre o ambiente e a condição de Knill–Laflamme.**

> **CH3 — Dualidade de Heisenberg** `THEOREM`
> *Enunciado.* $\operatorname{Tr}\big(A\,\mathcal N(\rho)\big)=\operatorname{Tr}\big(\rho\,\mathcal N^\dagger(A)\big)$.
> *Em Lean.* `trace_mul_chan`. *Prova.* PT3 (versão $E$) + CH1.

> **BL1 — Valor exato do operador de Knill–Laflamme** `THEOREM`
> *Enunciado.* Se $\omega$ é cego, então $V^\dagger(\mathbb 1\otimes Y)V=\operatorname{Tr}(Y\omega)\,\mathbb 1_L$.
> *Em Lean.* `dual_complement_eq_of_blind`.
> *Prova.* Para todo $\rho$: por CH2, $\operatorname{Tr}(\rho\,V^\dagger(\mathbb 1\otimes Y)V)=\operatorname{Tr}(Y\mathcal N^c(\rho))=\operatorname{Tr}(Y\operatorname{Tr}(\rho)\omega)=\operatorname{Tr}(\rho)\operatorname{Tr}(Y\omega)=\operatorname{Tr}\big(\rho\cdot\operatorname{Tr}(Y\omega)\mathbb 1\big)$. Os dois operadores têm os mesmos "testes", logo são iguais (F5).

> **BL2 — Cego ⇒ Knill–Laflamme** `THEOREM`
> *Em Lean.* `knillLaflamme_of_blind`. *Prova.* BL1 com $c(Y)=\operatorname{Tr}(Y\omega)$.

> **BL3 — Knill–Laflamme ⇒ cego** `THEOREM`
> *Enunciado.* Se $V^\dagger(\mathbb 1\otimes Y)V=c(Y)\mathbb 1$ para todo $Y$, existe $\omega$ com $\mathcal N^c(\rho)=\operatorname{Tr}(\rho)\omega$.
> *Em Lean.* `exists_blind_of_knillLaflamme`.
> *Prova.* (a) Se $L\neq\emptyset$, fixe $i_0$ e defina $\omega:=\mathcal N^c(|i_0\rangle\langle i_0|)$. (b) Para todo $Y$: $\operatorname{Tr}(Y\mathcal N^c(\rho))=\operatorname{Tr}(\rho\,c(Y)\mathbb 1)=c(Y)\operatorname{Tr}\rho$ (CH2 + hipótese), e, para $\rho=|i_0\rangle\langle i_0|$, $\operatorname{Tr}(Y\omega)=c(Y)$. Logo $\operatorname{Tr}(Y\mathcal N^c(\rho))=\operatorname{Tr}(\rho)\operatorname{Tr}(Y\omega)$ para todo $Y$, e F5 dá $\mathcal N^c(\rho)=\operatorname{Tr}(\rho)\,\omega$. (c) Se $L=\emptyset$ tudo é a matriz vazia e $\omega=0$ serve.
> **Teorema (forma de canais).** `exists_blind_iff_knillLaflamme`: $(\exists\omega\ \text{cego})\iff\text{Knill–Laflamme}$.

> **BL4 — O $\omega$ cego é um estado** `THEOREM`
> *Enunciado.* Se $V^\dagger V=\mathbb 1$, $L\neq\emptyset$ e $\omega$ é cego, então $\omega\succeq0$ e $\operatorname{Tr}\omega=1$.
> *Em Lean.* `blind_state`.
> *Prova.* $\omega=\mathcal N^c(|i_0\rangle\langle i_0|)=\operatorname{Tr}_R(V|i_0\rangle\langle i_0|V^\dagger)$. O argumento de $\operatorname{Tr}_R$ é $\succeq0$ (conjugação de $|i_0\rangle\langle i_0|\succeq0$), logo $\omega\succeq0$ por PT5. O traço: PT2 dá $\operatorname{Tr}\omega=\operatorname{Tr}(V|i_0\rangle\langle i_0|V^\dagger)=\operatorname{Tr}(|i_0\rangle\langle i_0|V^\dagger V)=\operatorname{Tr}(|i_0\rangle\langle i_0|)=1$. **Aqui entra a isometria** ($V^\dagger V=\mathbb 1$).

> **BL5 — Teorema 1, (3) ⇒ (2) (forma de Knill–Laflamme)** `THEOREM`
> *Enunciado.* Se para todo $O_L$ existe $O_R\in M_{|R|}$ com $(O_R\otimes\mathbb 1)V=VO_L$ **e** $(O_R^\dagger\otimes\mathbb 1)V=VO_L^\dagger$, então $V^\dagger(\mathbb 1\otimes Y)V=c(Y)\mathbb 1$ para todo $Y$.
> *Em Lean.* `blindComplement_of_reconstruction` (`Horizon/Codes/ReconstrucaoComplementoCego.lean`); em forma de canais, `blind_of_reconstruction`.
> *Prova.* Seja $X:=V^\dagger(\mathbb 1\otimes Y)V$.
> 1. Da segunda hipótese, tomando a adjunta: $V^\dagger(O_R\otimes\mathbb 1)=O_LV^\dagger$.
> 2. $(\mathbb 1\otimes Y)$ comuta com $(O_R\otimes\mathbb 1)$ (F2).
> 3. $XO_L=V^\dagger(\mathbb 1\otimes Y)VO_L=V^\dagger(\mathbb 1\otimes Y)(O_R\otimes\mathbb 1)V=V^\dagger(O_R\otimes\mathbb 1)(\mathbb 1\otimes Y)V=O_LV^\dagger(\mathbb 1\otimes Y)V=O_LX$.
> 4. Como $O_L$ é arbitrário, $X$ comuta com tudo, logo é escalar (F4).
> *Por que a segunda condição é indispensável.* Sem $(O_R^\dagger\otimes\mathbb 1)V=VO_L^\dagger$ o enunciado é **falso** (contraexemplo com $\dim L=2$, $R=\mathbb C^4$, $E=\mathbb C^2$, suportes ortogonais em $R$ mas estado de $E$ dependente do input; ver comentário no arquivo). A isometria **não** é usada nesta direção.
> *Leitura.* Se o "interior" é reconstruível em $R$ (como operadores), então o ambiente é cego.

---

## 5. Lema 0 — não se reconstrói um fator que não se acessa

Arquivo: `Horizon/Codes/KroneckerIdentidade.lean` · marco **M2** · `THEOREM`.

> **L0 — Lema 0** `THEOREM`
> *Enunciado.* Se $\mathcal H_R,\mathcal H_I\ne0$ e $A\otimes\mathbb 1_I=\mathbb 1_R\otimes B$, então existe $c$ com $A=c\,\mathbb 1_R$ e $B=c\,\mathbb 1_I$.
> *Em Lean.* `kron_one_eq_one_kron`.
> *Prova.* Entrada a entrada: $A_{ij}\delta_{kl}=\delta_{ij}B_{kl}$. (i) $i\ne j$, $k=l$ dá $A_{ij}=0$ (precisa de $I\ne\emptyset$). (ii) $k\ne l$, $i=j$ dá $B_{kl}=0$ (precisa de $R\neq\emptyset$). (iii) $i=j$, $k=l$ dá $A_{ii}=B_{kk}$ para todos $i,k$: todas as diagonais coincidem em $c$.
> *Hipóteses `Nonempty`.* Sem elas o enunciado é falso (se $R=\emptyset$ os dois lados são a matriz vazia e $B$ é arbitrário): o Lean obriga a explicitar.
> *Leitura.* Se o interior fosse um fator tensorial independente, nenhum operador não trivial dele coincidiria com um operador de $R$. Por isso o modelo é de **código**, não de fator (seção 1).

---

## 6. Teorema 1 e a recuperação exata

Arquivo: `Horizon/Quantum/Recovery.lean` · marcos **M3/M4** · `THEOREM`.

**Teorema 1 (complementaridade).** Seja $V:\mathcal H_L\to\mathcal H_R\otimes\mathcal H_E$ isometria, $L\ne\emptyset$. As condições:

1. **(Recuperação)** existe canal $\mathcal R$ em $R$ com $\mathcal R\circ\mathcal N=\mathrm{id}_L$;
2. **(Complemento cego)** existe estado $\omega$ com $\mathcal N^c(\rho)=\operatorname{Tr}(\rho)\,\omega$;
3. **(Reconstrução de operadores)** para todo $O_L$ existe $O_R$ com $O_RV=VO_L$ e $O_R^\dagger V=VO_L^\dagger$.

| Direção | Estado | Teorema Lean |
|---|---|---|
| (3) ⇒ (2) | `THEOREM` | `blind_of_reconstruction` (seção 4, BL5) |
| (2) ⇔ Knill–Laflamme | `THEOREM` | `exists_blind_iff_knillLaflamme` (BL2, BL3) |
| (2) ⇒ (1) | `THEOREM` | `exact_recovery_of_blind` (esta seção) |
| (3) ⇒ (1) | `THEOREM` | `exact_recovery_of_reconstruction` |
| (1) ⇒ (2) | `THEOREM` | `knillLaflamme_of_recovery`, `exists_blind_of_recovery` (seção 6.5) |
| (1) ⇔ (2) | `THEOREM` | `recovery_iff_blind` |
| (2) ⇒ (3) | `THEOREM` | `reconstruction_of_blind` (seção 6.6) |
| (3) ⇔ (2) | `THEOREM` | `reconstruction_iff_blind` |

`FACT` na literatura: todas as equivalências (Knill–Laflamme 1997; Bény–Kempf–Kribs 2007; Harlow 2017).

### 6.1 O que significa "existe canal de recuperação" em Lean

Um canal CPTP de $R$ para $L$ na forma de Kraus é $\mathcal R(X)=\sum_iM_iXM_i^\dagger$ com $M_i\in M_{|L|\times|R|}$ e **preservação de traço** $\sum_iM_i^\dagger M_i=\mathbb 1_R$. O enunciado formalizado é

$$\exists\,M:E\sqcup R\to M_{|L|\times|R|}(\mathbb C):\quad \sum_iM_i^\dagger M_i=\mathbb 1_R\ \ \wedge\ \ \forall\rho,\ \sum_iM_i\,\mathcal N(\rho)\,M_i^\dagger=\rho.$$

O tipo de índices é `e ⊕ r` (a construção usa $|E|+|R|$ operadores de Kraus). Completamente positivo é automático na forma de Kraus. A hipótese $L\ne\emptyset$ é necessária: sem ela não há canal trace-preserving de $R\ne0$ para um espaço nulo.

### 6.2 Passo A — operadores de Kraus e relações de Gram

> **RC1 — $\mathcal N$ na forma de Kraus** `THEOREM`
> *Enunciado.* $\mathcal N(\rho)=\sum_aK_a\rho K_a^\dagger$ com $(K_a)_{im}=V_{(i,a),m}$.
> *Em Lean.* `kraus`, `chan_eq_sum_kraus`. *Prova.* $(V\rho V^\dagger)_{(i,a),(j,a)}=\sum_{m,n}V_{(i,a),m}\rho_{mn}\overline{V_{(j,a),n}}$ e soma em $a$.

> **RC2 — Gram dos operadores de Kraus** `THEOREM`
> *Enunciado.* $K_p^\dagger K_q=V^\dagger\big(\mathbb 1\otimes|p\rangle\langle q|\big)V$.
> *Em Lean.* `kraus_gram`. *Prova.* Entrada $(m,n)$: ambos os lados valem $\sum_i\overline{V_{(i,p),m}}V_{(i,q),n}$.
> **Corolário RC2′** (`kraus_gram_of_blind`). Se $\omega$ é cego: $K_p^\dagger K_q=\omega_{qp}\,\mathbb 1_L$. *Prova:* RC2 + BL1 com $Y=|p\rangle\langle q|$, e $\operatorname{Tr}(|p\rangle\langle q|\omega)=\omega_{qp}$.
> *Leitura.* É a condição de Knill–Laflamme **nos operadores de erro $K_a$**: o "produto" de dois erros, visto no código, é um número.

### 6.3 Passo B — girar a família de Kraus para diagonalizar $\omega$

Os $K_a$ não são ortogonais entre si ($\omega$ geral não é diagonal). Uma **mudança unitária de base no ambiente** $E$ não altera $\mathcal N$ e pode diagonalizar a matriz de Gram.

> **RC3 — Teorema espectral em forma de uso** `THEOREM` (`exists_spectral`).
> $A\succeq0\Rightarrow\exists U,\lambda:\ UU^\dagger=U^\dagger U=\mathbb 1,\ \lambda_s\ge0,\ A=U\operatorname{diag}(\lambda)U^\dagger$.

Aplica-se a $\omega^T$ (que é $\succeq0$ porque $\omega$ é). Define-se a família rodada
$$F_s=\sum_pU_{ps}\,K_p\qquad(\texttt{rot}).$$

> **RC4 — Gram da família rodada** `THEOREM` (`rot_gram`).
> $F_s^\dagger F_t=(U^\dagger\omega^TU)_{st}\,\mathbb 1_L$. Com $\omega^T=U\operatorname{diag}(\lambda)U^\dagger$ e $U^\dagger U=\mathbb 1$, $U^\dagger\omega^TU=\operatorname{diag}(\lambda)$, logo
> $$F_s^\dagger F_t=\delta_{st}\,\lambda_s\,\mathbb 1_L.$$
> *Prova.* $F_s^\dagger F_t=\sum_{p,q}\overline{U_{ps}}U_{qt}\,K_p^\dagger K_q=\sum_{p,q}\overline{U_{ps}}\,\omega_{qp}\,U_{qt}\,\mathbb 1=(U^\dagger\omega^TU)_{st}\mathbb 1$ (RC2′).

> **RC5 — A rotação não muda o canal** `THEOREM` (`rot_sum`).
> $\sum_sF_s\rho F_s^\dagger=\sum_pK_p\rho K_p^\dagger=\mathcal N(\rho)$.
> *Prova.* Expandir; o coeficiente de $K_p\rho K_q^\dagger$ é $\sum_sU_{ps}\overline{U_{qs}}=(UU^\dagger)_{pq}=\delta_{pq}$.

> **RC5′ — soma dos autovalores** (dentro de `exact_recovery_of_blind`). $\sum_s\lambda_s=\operatorname{Tr}\omega^T=\operatorname{Tr}\omega=1$ (BL4, e $\operatorname{Tr}(U\Lambda U^\dagger)=\operatorname{Tr}(\Lambda U^\dagger U)=\operatorname{Tr}\Lambda$).

*Leitura:* depois de girar, $\mathcal N(\rho)=\sum_s\lambda_s\,W_s\rho W_s^\dagger$ com $W_s=F_s/\sqrt{\lambda_s}$ **isometrias com imagens mutuamente ortogonais** ($W_s^\dagger W_t=\delta_{st}\mathbb 1_L$). Cada $W_s$ copia $L$ em uma "fatia" ortogonal de $R$, e uma probabilidade $\lambda_s$ escolhe a fatia: é exatamente a estrutura de um código corretor de erros.

### 6.4 Passo C — recuperar

> **RC6 — Coeficientes e operadores de recuperação** `THEOREM`
> $c_s=1/\sqrt{\lambda_s}$ se $\lambda_s>0$ e $c_s=0$ caso contrário (`coef`), $M_s=c_s\,F_s^\dagger$ (`recM`).
> * `coef_mul_lam`: $c_s\lambda_s=\sqrt{\lambda_s}$ (se $\lambda_s>0$: $\lambda_s=\sqrt{\lambda_s}^2$; senão ambos 0).
> * `recM_mul`: $M_sF_t=\delta_{st}\sqrt{\lambda_s}\,\mathbb 1_L$. *Prova:* RC4 e `coef_mul_lam`.
> * `F_eq_zero_of_lam_zero`: $\lambda_s=0\Rightarrow F_s=0$. *Prova:* $F_s^\dagger F_s=0\Rightarrow F_s=0$ (se $A^\dagger A=0$ então $\sum|A_{ij}|^2=0$).

> **RC7 — A recuperação no suporte** `THEOREM` (`recover_support`).
> $$\sum_sM_s\,\mathcal N(\rho)\,M_s^\dagger=\rho.$$
> *Prova.* $M_s\mathcal N(\rho)M_s^\dagger=\sum_t(M_sF_t)\rho(M_sF_t)^\dagger$ e, por `recM_mul`, só sobra $t=s$: $\sqrt{\lambda_s}\cdot\sqrt{\lambda_s}\,\rho=\lambda_s\rho$. Somando em $s$: $(\sum_s\lambda_s)\rho=\rho$ (RC5′).

**O problema que sobra: preservação de traço.** $P:=\sum_sM_s^\dagger M_s$ não é $\mathbb 1_R$; é o **projetor sobre a união das imagens** dos $F_s$ (o "suporte" do código dentro de $R$). Falta o complemento.

> **RC8 — $P$ é projetor e fixa as imagens dos $F_t$** `THEOREM`
> `supp_mul_F`: $PF_t=F_t$. *Prova:* $PF_t=\sum_sM_s^\dagger(M_sF_t)=M_t^\dagger\sqrt{\lambda_t}=\overline{c_t}\sqrt{\lambda_t}\,F_t=F_t$ se $\lambda_t>0$; se $\lambda_t=0$, $F_t=0$.
> `supp_herm`: $P^\dagger=P$. `supp_idem`: $P^2=P$ (porque $PM_s^\dagger=M_s^\dagger$, consequência de `supp_mul_F`).

> **RC9 — Completar com o complemento do suporte** `THEOREM` (`exists_recovery_of_gram`).
> Seja $Q=\mathbb 1-P$ (também projetor, e $QF_t=0$). Fixe $l_0\in L$ e defina $M'_j=|l_0\rangle\langle j|\,Q$ para $j\in R$. A família $\{M_s\}_{s\in E}\cup\{M'_j\}_{j\in R}$ satisfaz:
> * **Trace-preserving:** $\sum_jM'^\dagger_jM'_j=Q\big(\sum_j|j\rangle\langle j|\big)Q=Q^2=Q$ e $P+Q=\mathbb 1$.
> * **Recupera:** $M'_j\mathcal N(\rho)M'^\dagger_j=|l_0\rangle\langle j|\,Q\mathcal N(\rho)Q\,|j\rangle\langle l_0|=0$, pois $Q\mathcal N(\rho)=\sum_a(QF_a)\rho F_a^\dagger=0$. Os termos extras não atrapalham e RC7 dá $\rho$.
> *Leitura.* O termo $M'$ trata a parte de $R$ que **não** é imagem de $\mathcal N$: ali o recuperador devolve um estado qualquer ($|l_0\rangle\langle l_0|$), só para ser um canal bem definido.

> **RC10 — Teorema 1, (2) ⇒ (1)** `THEOREM` (`exact_recovery_of_blind`).
> *Hipóteses:* $V^\dagger V=\mathbb 1$, $L\ne\emptyset$, $\omega$ cego. *Conclusão:* o canal de recuperação da seção 6.1.
> *Prova.* BL4 ($\omega$ é estado) + RC3 + RC4 + RC5 + RC9.

> **RC11 — Teorema 1, (3) ⇒ (1)** `THEOREM` (`exact_recovery_of_reconstruction`). Composição: BL5 ($\Rightarrow$ cego) e RC10.

### 6.5 (1) ⇒ (2): recuperação exata implica complemento cego

Arquivo: `Horizon/Quantum/RecoveryConverse.lean` · `THEOREM`. **Não usa** que $V$ seja isometria.

> **CV1 — Uma decomposição de Kraus da identidade é feita de múltiplos da identidade** `THEOREM` (`kraus_of_identity`)
> *Enunciado.* Se $\sum_jA_j\rho A_j^\dagger=\rho$ para todo $\rho\in M_{|L|}$ ($L\ne\emptyset$), então $A_j=\alpha_j\mathbb 1$ para escalares $\alpha_j$.
> *Prova.* (i) Tome $\rho=|p\rangle\langle q|$ e leia a entrada $(x,y)$: $\sum_jA_j(x,p)\overline{A_j(y,q)}=\delta_{xp}\delta_{yq}$. (ii) Com $(y,q)=(x,p)$ e $x\ne p$: $\sum_j|A_j(x,p)|^2=0$, logo $A_j(x,p)=0$ (`eq_zero_of_sum_mul_conj`). (iii) Para as diagonais, $\sum_j|A_j(x,x)-A_j(y,y)|^2=1-1-1+1=0$ (quatro usos de (i)), logo $A_j(x,x)=A_j(y,y)$: é a igualdade em Cauchy–Schwarz de dois vetores unitários com produto interno 1. (iv) Portanto $A_j=\alpha_j\mathbb 1$ com $\alpha_j=A_j(i_0,i_0)$.

> **CV2 — $V^\dagger(\mathbb 1\otimes Y)V=\sum_{p,q}Y_{pq}\,K_p^\dagger K_q$** `THEOREM` (`dual_complement_eq_sum_kraus`). Entrada a entrada; é a linearidade de RC2 em $Y$.

> **CV3 — (1) ⇒ (2)** `THEOREM` (`knillLaflamme_of_recovery`, `exists_blind_of_recovery`)
> *Prova.* $A_{(i,a)}:=M_iK_a$ é uma família de Kraus da identidade (porque $\sum_iM_i\mathcal N(\rho)M_i^\dagger=\rho$ e RC1), logo $A_{(i,a)}=\alpha_{ia}\mathbb 1$ (CV1). Usando $\sum_iM_i^\dagger M_i=\mathbb 1$:
> $$K_p^\dagger K_q=K_p^\dagger\Big(\sum_iM_i^\dagger M_i\Big)K_q=\sum_i(M_iK_p)^\dagger(M_iK_q)=\Big(\sum_i\overline{\alpha_{ip}}\alpha_{iq}\Big)\mathbb 1.$$
> Por CV2, $V^\dagger(\mathbb 1\otimes Y)V$ é escalar para todo $Y$ (Knill–Laflamme), e BL3 dá o $\omega$ cego.
> *Leitura.* Se existe um recuperador, o ambiente não pode ter aprendido nada: todo "erro" $K_p^\dagger K_q$ é invisível no código.

> **CV4 — (1) ⇔ (2)** `THEOREM` (`recovery_iff_blind`), com $V^\dagger V=\mathbb 1$, $L\ne\emptyset$: CV3 e RC10.

### 6.6 (2) ⇒ (3): complemento cego implica reconstrução de operadores

Arquivo: `Horizon/Quantum/Reconstruction.lean` · `THEOREM`.

> **RO1 — Reformulação por Kraus** `THEOREM` (`kron_one_mul_eq_iff`)
> *Enunciado.* $(R\otimes\mathbb 1_E)V=VO\iff RK_a=K_aO$ para todo $a\in E$.
> *Prova.* Olhando a "fatia" $a$ de $E$: $((R\otimes\mathbb 1)V)_{(i,a),m}=(RK_a)_{im}$ e $(VO)_{(i,a),m}=(K_aO)_{im}$.

> **RO0 — $M_iK_a$ é escalar** `THEOREM` (`recovery_scalar`, em `RecoveryConverse.lean`)
> *Enunciado.* Sob $\sum_iM_i\mathcal N(\rho)M_i^\dagger=\rho$ ($L\ne\emptyset$), existe $\alpha_{ia}$ com $M_iK_a=\alpha_{ia}\mathbb 1$. *Prova.* É CV1 aplicado a $A_{(i,a)}=M_iK_a$ (família de Kraus da identidade, por RC1).

> **RO2 — Núcleo algébrico** `THEOREM` (`heisenberg_recovery_mul_kraus`)
> *Enunciado.* Se $M_iK_a=\alpha_{ia}\mathbb 1$ (RO0) e $\sum_iM_i^\dagger M_i=\mathbb 1$, então $\big(\sum_iM_i^\dagger OM_i\big)K_a=K_aO$ para todo $O$.
> *Prova.* (i) $K_a=\big(\sum_iM_i^\dagger M_i\big)K_a=\sum_iM_i^\dagger(M_iK_a)=\sum_i\alpha_{ia}M_i^\dagger$. (ii) $\big(\sum_iM_i^\dagger OM_i\big)K_a=\sum_iM_i^\dagger O\,\alpha_{ia}=\big(\sum_i\alpha_{ia}M_i^\dagger\big)O=K_aO$.

> **RO3 — Teorema 1, (2) ⇒ (3)** `THEOREM` (`reconstruction_of_blind`)
> *Enunciado.* Se $V^\dagger V=\mathbb 1$, $L\ne\emptyset$ e $\omega$ é cego, então para todo $O_L$ existe $O_R\in M_{|R|}$ com $(O_R\otimes\mathbb 1)V=VO_L$ **e** $(O_R^\dagger\otimes\mathbb 1)V=VO_L^\dagger$.
> *Prova.* Seja $\{M_i\}$ o recuperador de RC10 e $O_R:=\sum_iM_i^\dagger O_LM_i=\mathcal R^\dagger(O_L)$ (adjunto de Heisenberg do recuperador). A primeira condição é RO1 + RO2. Para a segunda: $O_R^\dagger=\sum_iM_i^\dagger O_L^\dagger M_i$, que é o mesmo operador construído a partir de $O_L^\dagger$; vale RO2 com $O_L^\dagger$.
> *Leitura.* O operador do interior reconstruído em $R$ é o recuperador "puxado para trás": $O_R=\mathcal R^\dagger(O_L)$. Isto mostra que a construção $O_R=\mathcal R^\dagger(O_L)$ funciona no código. A coincidência com $U_R(O_L\otimes\mathbb 1)U_R^\dagger$ **não** vale como matrizes, só sobre a imagem de $\mathcal N$ (seção 6.9).

> **RO4 — Teorema 1 completo** `THEOREM` (`reconstruction_iff_blind`, com `recovery_iff_blind`): (1) ⇔ (2) ⇔ (3), para $V^\dagger V=\mathbb 1$ e $L\ne\emptyset$.

### 6.7 O que ainda falta (`PENDENTE`)

* Comparação com Harlow: **feita na forma correta** (seção 6.9: iguais só sobre a imagem de $\mathcal N$). O teorema de estrutura foi provado na forma de isometria parcial (seção 6.10); a forma com $U$ unitária exige uma hipótese extra de dimensão (ver §6.10).
* O mapa de **Petz** (P1–P4) já está provado: ver seção 6.8; falta o caso aproximado (P5/P6).
* Versão **aproximada** (Kretschmann–Schlingemann–Werner, JRSWW) e **subálgebras** (reconstrução parcial; só a ida A0 e o exemplo A1 estão em Lean, §6.33).
* Código $[[5,1,3]]$: cortes de cauda feitos (seção 6.11); faltam os demais $E$ (simetria) e a descrição por estabilizadores.
* **Dependência de estado** quando $\dim L$ excede o que $R$ codifica.

### 6.8 O mapa de Petz (P1–P4) — `Horizon/Recovery/PinvSqrt.lean`, `Horizon/Recovery/Petz.lean`

**Objetos.** Seja $\mathcal N(\rho)=\sum_aK_a\rho K_a^\dagger$ com $\sum_aK_a^\dagger K_a=\mathbb 1$, $\sigma=s\,s$ ($s=s^\dagger$) um estado de referência e $\tau=\mathcal N(\sigma)$. Seja $S$ a **pseudo-inversa da raiz** de $\tau$: se $\tau=U\operatorname{diag}(\lambda)U^\dagger$ ($\lambda\ge0$) então $S=U\operatorname{diag}(g(\lambda))U^\dagger$, com $g(x)=1/\sqrt x$ para $x>0$ e $g(0)=0$ (`pinvFun`, `IsPinvSqrt`). **A hipótese de suporte é explícita**: tudo vale para qualquer $S$ que satisfaça `IsPinvSqrt τ S`, e `exists_isPinvSqrt` garante a existência para $\tau\succeq0$. ($\Pi$ é projetor hermitiano com $\Pi\tau=\tau$, isto é, $\operatorname{im}\Pi\supseteq\operatorname{im}\tau$; a igualdade dos postos não foi provada e nada depende dela.) O mapa de Petz tem Kraus $M_a=s\,K_a^\dagger S$ (`petzM`), com $s$ hermitiana qualquer tal que $ss=\sigma$ (o Petz canônico é $s\succeq0$; o teorema P1 vale para todo $s$ e P4 usa $s=c\mathbb 1$, $c>0$; o mapa é invariante por escala de $\sigma$) e $\mathcal R(X)=\sum_aM_aXM_a^\dagger$ (`petz`).

| ID | Enunciado | Lean | Etiqueta |
|---|---|---|---|
| PZ0 | $S=S^\dagger$; $\Pi:=S\tau S$ é projetor hermitiano; $\Pi\tau=\tau$; $\tau x=\mu x\Rightarrow Sx=g(\mu)x$ | `IsPinvSqrt.herm/proj_herm/proj_idem/proj_mul/mul_eigen` | `THEOREM` |
| P2 | $\mathcal R(X)=s\,\mathcal N^\dagger(SXS)\,s$, com $\mathcal N^\dagger(Y)=\sum K_a^\dagger YK_a$ | `petz_eq` | `THEOREM` |
| P3 | $\sum_aM_a^\dagger M_a=S\tau S=\Pi$ (preserva traço **no suporte** de $\tau$; que $\Pi=\mathbb 1$ quando $\tau$ tem posto cheio é imediato ($\lambda>0$), mas **não** foi formalizado) | `petz_tp` | `THEOREM` |
| P1 | $\mathcal R(\mathcal N(\sigma))=\sigma$ | `petz_fixes` | `THEOREM` |
| P4 | complemento cego (+ isometria) e $\sigma=c^2\mathbb 1$ ⇒ $\mathcal R(\mathcal N(\rho))=\rho$ $\forall\rho$ | `petz_recovers_of_gram`, `petz_recovers_of_blind` | `THEOREM` |

**Prova de P2/P3 (cálculo direto).** Como $M_a^\dagger=SK_as$ (pois $s,S$ hermitianas), $M_aXM_a^\dagger=sK_a^\dagger(SXS)K_as$; somar em $a$ dá P2. Para P3 (conta separada): $M_a^\dagger M_a=SK_a\,ss\,K_a^\dagger S$, e $\sum_aK_a\sigma K_a^\dagger=\tau$ dá $S\tau S$.

**Prova de P1 (o ponto delicado).** Por P2, $\mathcal R(\tau)=s\sum_aK_a^\dagger\Pi K_a\,s$. Afirmação: $\Pi K_as=K_as$. Prova: $Y_a:=(\mathbb 1-\Pi)K_as$ satisfaz $\sum_aY_aY_a^\dagger=(\mathbb 1-\Pi)\tau(\mathbb 1-\Pi)=\tau-\Pi\tau-\tau\Pi+\Pi\tau\Pi=0$ (usa $\Pi\tau=\tau$, $\tau\Pi=\tau$ — por hermiticidade — e $s^\dagger=s$), e uma soma de positivos que se anula força cada $Y_a=0$ (`eq_zero_of_sum_mul_conjTranspose_eq_zero`: a diagonal dá $\sum|Y_{a,im}|^2=0$). Logo $sK_a^\dagger\Pi K_as=(\Pi K_as)^\dagger(K_as)=sK_a^\dagger K_as$ e, somando, $s(\sum K_a^\dagger K_a)s=ss=\sigma$.

**Prova de P4.** Com $F=\mathrm{rot}\,K\,U$ a família rodada do Teorema 1 ($F_s^\dagger F_t=\delta_{st}\lambda_s\mathbb 1$, $\sum\lambda_s=1$) e $\sigma=c^2\mathbb 1$:
1. (`rot_dual`) $\sum_sF_s^\dagger YF_s=\sum_aK_a^\dagger YK_a$ para $U$ unitária — o adjunto não depende da escolha de Kraus.
2. $\tau F_s=c^2\lambda_sF_s$ (usa $F_t^\dagger F_s=\delta\lambda\mathbb 1$), logo $SF_s=g(c^2\lambda_s)F_s$ (PZ0, autovetores) e $F_s^\dagger S=g(c^2\lambda_s)F_s^\dagger$.
3. Portanto $c^2F_s^\dagger(SXS)F_s=c^2g(c^2\lambda_s)^2\,F_s^\dagger XF_s=\lambda_s^{-1}F_s^\dagger XF_s=M^{\rm rec}_sXM_s^{\rm rec\,\dagger}$, com $M^{\rm rec}_s=F_s^\dagger/\sqrt{\lambda_s}$ (`real_aux`); se $\lambda_s=0$ então $F_s=0$ e ambos os lados são $0$.
4. Assim $\mathcal R=\sum_sM^{\rm rec}_s(\cdot)M^{\rm rec\,\dagger}_s$ para **todo** $X$ (`hterm`), e `recover_support` (seção 6.4) dá $\mathcal R\mathcal N(\rho)=\rho$.

**Leitura física.** O mapa de Petz — universal, definido só por $\mathcal N$ e $\sigma$ — **é** a recuperação exata quando o interior é protegido (complemento cego); não é preciso inventar o decodificador. **Não provado aqui:** que o Petz seja quase ótimo para complemento *aproximadamente* cego (Barnum–Knill; Junge et al.), nem que $\mathcal R^\dagger(O_L)$ coincida com o operador de Harlow.

**Espelho numérico.** `petz_kraus` implementa exatamente $M_a=\sigma^{1/2}K_a^\dagger S$; testes `test_petz_p1_*` (também em códigos **não** cegos, onde P1 vale mesmo assim; que o Petz **não** recupera exatamente fora do caso cego é visto na Fig. 2 ($F_e\approx1/4$) e seria consequência de CV3 estendido ao Petz — **não formalizado**) e `test_petz_p3_*` (projetor com traço = posto de $\tau$, com $\tau$ singular).

### 6.9 Unicidade da reconstrução e comparação com Harlow — `Horizon/Quantum/ReconstructionUnique.lean`

**A pergunta, corrigida.** Na seção 6.6 deixei em aberto se $\mathcal R^\dagger(O_L)$ "é" $U_R(O_L\otimes\mathbb 1)U_R^\dagger$. Como estava escrita, a pergunta é mal posta: a condição $(R\otimes\mathbb 1)V=VO_L$ só olha $R$ **sobre os vetores $K_a|m\rangle$** (a imagem de $\mathcal N$); fora dela, $R$ é livre. Logo a igualdade como matrizes é **falsa em geral**, e a pergunta certa é: os dois operadores coincidem onde a condição os determina?

| ID | Enunciado | Lean | Etiqueta |
|---|---|---|---|
| UN1 | $(R\otimes\mathbb 1)V=VO=(R'\otimes\mathbb 1)V\Rightarrow(R-R')K_a=0\ \forall a$ | `reconstruction_sub_mul_kraus` | `THEOREM` |
| UN2 | nas mesmas hipóteses, $R\,\mathcal N(\rho)=R'\,\mathcal N(\rho)$ para todo $\rho$ | `reconstruction_agree_on_range` | `THEOREM` |
| HA1 | se $K_a=U B_a$, $U^\dagger U=\mathbb 1$, $(B_a)_{i,m}=\delta_{i_1,m}\chi(i_2,a)$ ($r\simeq l\times r_2$), então $U(O\otimes\mathbb 1_{r_2})U^\dagger$ é uma reconstrução | `harlowOp_reconstruction` | `THEOREM` |
| HA2 | para **qualquer** recuperador exato $\{M_i\}$ ($\sum M^\dagger M=\mathbb 1$, $\sum M\mathcal N(\rho)M^\dagger=\rho$) e $K_a=UB_a$: $(\sum M_i^\dagger O_LM_i)\,\mathcal N(\rho)=U(O_L\otimes\mathbb 1)U^\dagger\,\mathcal N(\rho)$ (sem `IsBlind`: ele decorre de $K_a=UB_a$ + isometria) | `harlow_agrees_with_recovery` | `THEOREM` |

**Prova de UN1/UN2.** Pela reformulação de Kraus (RO1), cada hipótese equivale a $RK_a=K_aO$; subtraindo, $(R-R')K_a=0$. Como $\mathcal N(\rho)=\sum_aK_a\rho K_a^\dagger$, $(R-R')\mathcal N(\rho)=\sum_a[(R-R')K_a]\rho K_a^\dagger=0$.

**Prova de HA1.** $\mathcal H:=U\,T\,U^\dagger$ com $T=O\otimes\mathbb 1$. Então $\mathcal HK_a=UT(U^\dagger U)B_a=UTB_a$, e $TB_a=B_aO$ (entrada $(i,m)$: ambos valem $O_{i_1,m}\,\chi(i_2,a)$, usando a soma sobre $j\simeq(j_1,j_2)$ com $\delta_{i_2,j_2}$ e $\delta_{j_1,m}$). Portanto $\mathcal HK_a=UB_aO=K_aO$.

**Leitura física.** Duas descrições do "mesmo" operador do interior (a de Harlow, via estrutura tensorial, e a do recuperador, via Kraus) **concordam em todo estado que o exterior realmente vê**, isto é, na imagem de $\mathcal N$; discordam em partes do espaço de $R$ que nenhum estado do código ocupa — e isso é esperado, não um defeito: aí a condição não impõe nada. O espelho numérico (`test_harlow_form_agrees_with_recovery_on_range_only`) mostra as duas coisas: igualdade em $\mathcal N(\rho)$ e $\lVert O_R-O_H\rVert>0$ como matrizes.

**Não provado:** o *teorema de estrutura* de Harlow (todo código com complemento cego tem a forma $K_a=UB_a$); aqui a forma entra como **hipótese** (com $U$ unitária ela é falsa em geral; ver §6.10). Não formalizado (imediato): que $U(O\otimes\mathbb 1)U^\dagger$ também satisfaz a condição com adjunto, pois $(U(O\otimes\mathbb 1)U^\dagger)^\dagger=U(O^\dagger\otimes\mathbb 1)U^\dagger$; basta HA1 com $O^\dagger$ (e UN2 para a unicidade).

**Nota numérica.** O teste usa o $\mathcal R^\dagger$ do Petz, que vale $0$ fora da imagem; o recuperador de `exact_recovery_of_blind` vale $\langle l_0|O_L|l_0\rangle$ ali. Ambos coincidem com Harlow na imagem — é exatamente o que UN2 prevê.

### 6.10 Teorema de estrutura (forma de Harlow com isometria parcial) — `Horizon/Quantum/HarlowStructure.lean`

**Enunciado (`harlowData_of_blind`, `THEOREM`).** Se $V^\dagger V=\mathbb 1$, $L\ne\emptyset$ e o complemento é cego, existem $W_s:\mathbb C^l\to\mathbb C^r$ ($s\in E$), coeficientes $\chi_{ps}$ e $\nu_s\in\{0,1\}$ com
$$K_p=\sum_s\chi_{ps}W_s,\qquad W_s^\dagger W_t=\delta_{st}\,\nu_s\,\mathbb 1,\qquad \chi_{ps}=0\text{ se }\nu_s=0 .$$
Em palavras: $V=(W\otimes\mathbb 1_E)(\mathbb 1_L\otimes|\chi\rangle)$, com $|\chi\rangle=\sum\chi_{ps}|s\rangle|p\rangle$ e $W:\mathbb C^l\otimes\mathbb C^e\to\mathbb C^r$ **isometria parcial** — o interior $L$ é embutido isometricamente em $R$ e o ambiente só entra no vetor $\chi$.

**Prova.** Diagonalize $\omega^T=U\operatorname{diag}(\lambda)U^\dagger$ e use as famílias rodadas $F_s=\sum_pU_{ps}K_p$ (seção 6.3: $F_s^\dagger F_t=\delta_{st}\lambda_s\mathbb 1$). Defina $W_s=F_s/\sqrt{\lambda_s}$ se $\lambda_s>0$ (senão $0$), $\nu_s=[\lambda_s>0]$ e $\chi_{ps}=\overline{U_{ps}}\sqrt{\lambda_s}$.
1. Gram: $W_s^\dagger W_t=\delta_{st}\lambda_s^{-1}\lambda_s\mathbb 1=\delta_{st}\nu_s\mathbb 1$.
2. Inversão da rotação (`kraus_eq_sum_rot`): $\sum_s\overline{U_{ps}}F_s=\sum_q\big(\sum_sU_{qs}\overline{U_{ps}}\big)K_q=K_p$ porque $UU^\dagger=\mathbb 1$.
3. Se $\lambda_s>0$: $\overline{U_{ps}}\sqrt{\lambda_s}\,W_s=\overline{U_{ps}}F_s$. Se $\lambda_s=0$: $F_s=0$ (pois $\|F_s\|^2\propto\lambda_s$) e $\chi_{ps}=0$. Logo $K_p=\sum_s\chi_{ps}W_s$.

**Corolário (`structure_operator_reconstruction`).** $\mathcal H(O):=\sum_sW_sOW_s^\dagger$ satisfaz $\mathcal H(O)K_p=K_pO$. Prova: $\mathcal H(O)K_p=\sum_{s,t}\chi_{pt}W_sO(W_s^\dagger W_t)=\sum_s\chi_{ps}\nu_sW_sO=\sum_s\chi_{ps}W_sO=K_pO$ (usa $\chi\nu=\chi$). Com UN2 (`structure_agrees_on_range`), toda reconstrução coincide com $\mathcal H(O)$ sobre a imagem de $\mathcal N$.

| ID | Lean | Etiqueta |
|---|---|---|
| ST1 | `kraus_eq_sum_rot` | `THEOREM` |
| ST2 | `harlowData_of_blind` | `THEOREM` |
| ST3 | `structure_operator_reconstruction`, `structure_agrees_on_range` | `THEOREM` |
| ST4 | recíproca: `HarlowData V` ⇒ complemento cego (`blind_of_harlowData`, via `blind_of_reconstruction`; sem $V^\dagger V=\mathbb 1$) | `THEOREM` |

**Leitura física.** É a versão matemática de "o interior é *embutido isometricamente* em $R$ sem ser tocado pelo ambiente (não é clonagem)": o ambiente só vê $\chi$, que não depende do estado de $L$ — exatamente a definição de complemento cego, agora em forma construtiva.

**Não provado, e falso em geral.** A forma $K_a=UB_a$ de HA1, com $U$ **unitária**, não segue só do complemento cego: HA1 supõe $R\simeq L\otimes R_2$, logo $|L|$ divide $|R|$. *Contraexemplo:* a inclusão $\mathbb C^2\to\mathbb C^3$ com $|E|=1$ é cega, mas $3$ não é múltiplo de $2$. O que vale sempre é a isometria parcial $W$, isto é, $R\simeq(L\otimes R_2)\oplus R_3$ com $R_3$ o complemento da imagem. A versão com $U$ unitária fica **pendente** sob a hipótese extra $|L|\mid|R|$. (Correção de 2026-12-24: antes o texto a tratava como mera extensão de isometria.)  **Espelho numérico:** `harlow_structure`, `test_harlow_structure_data_on_blind_code`.

### 6.11 O código de 5 qubits `[[5,1,3]]` em Lean — `Horizon/Codes/CincoQubits.lean`

**Objeto.** $|0_L\rangle=\tfrac14\sum_{x}\pm|x\rangle$ (16 termos), $|1_L\rangle=X^{\otimes5}|0_L\rangle$; $V=A/4$ com $A\in\{-1,0,1\}^{32\times2}$ (listas `a0`, `a1`; qubit 0 = bit mais significativo). Particionamos $x=\varepsilon i+a$, com $i\in\mathrm{Fin}\,\rho$ (qubits acessíveis $R$) e $a\in\mathrm{Fin}\,\varepsilon$ (os **últimos** qubits, $E$).

**Método (sem `native_decide`).** Tudo se reduz a fatos **inteiros decidíveis** pelo kernel: o Gram $G_{pq}=\sum_iA_{ip\cdot}^{\!T}A_{iq\cdot}$ ($2\times2$) é escalar? A ponte para $\mathbb C$ é `kraus_fiveV_entry`: $(K_p^\dagger K_q)_{mn}=\tfrac1{16}G_{pq,mn}$. Por `dual_complement_eq_sum_kraus` (CV), Gram escalar ⇒ Knill–Laflamme ⇒ complemento cego (`fiveV_blind_of_gram`).

| ID | Enunciado | Lean | Etiqueta |
|---|---|---|---|
| FQ1 | $V^\dagger V=\mathbb 1$ para os cortes de 1 e 2 qubits | `fiveV_isometry`, `iso_tail1/2` | `THEOREM` |
| FQ2 | $E$ = último qubit: complemento cego | `five_tail1` | `THEOREM` |
| FQ3 | $E$ = últimos 2 qubits: complemento cego | `five_tail2` | `THEOREM` |
| FQ4 | recuperação exata do qubit lógico a partir dos 3 primeiros qubits (Teorema 1 aplicado) | `five_qubit_exact_recovery` | `THEOREM` |
| FQ5 | reconstrução de operadores (qualquer $O_L$ ↦ $R$ nos 3 primeiros qubits) | `five_qubit_reconstruction` | `THEOREM` |
| FQ6 | $E$ = últimos 3 qubits: **não** cego (testemunha: $(K_0^\dagger K_2)_{01}=-2/16\ne0$) | `five_tail3_not_blind` | `THEOREM` |

**Leitura física** (em Lean: só os 2 últimos qubits e um corte de 3; o caso geral vale por simetria e pelo espelho numérico). O código corrige o apagamento de 2 qubits (distância 3 ⇒ $d-1=2$): o ambiente com 2 qubits não aprende nada sobre o qubit lógico, logo os outros 3 qubits o recuperam exatamente (FQ4) e todo operador lógico tem representante neles (FQ5). Com 3 qubits no ambiente, o complemento já carrega informação (FQ6) — a fronteira é nítida e não é um efeito de aproximação.

**Escopo — o que NÃO foi formalizado.** Só os cortes com $E$ = *cauda* de 1, 2 e 3 qubits. Que **todo** $E$ com $|E|\le2$ (10 pares) seja cego decorre da simetria cíclica do código e de permutações de qubits, mas isso **não** está em Lean (hoje só no espelho numérico, `five_qubit_blindness`). Tampouco foi formalizado que $V$ é a projeção do estabilizador $XZZXI$ (as amplitudes são dadas explicitamente e conferidas contra o Python por `test_lean_five_qubit_amplitudes_match_python`), nem que $d=3$ como propriedade do estabilizador. Para FQ6 basta um corte (3 qubits na cauda); ele não prova sozinho que *nenhum* conjunto de 3 qubits é cego.

### 6.12 Knill–Laflamme aproximado, fase 1: dualidade em norma de Hilbert–Schmidt — `Horizon/Quantum/ApproxBlind.lean`

**Por que uma "fase 1".** O teorema aproximado completo (Kretschmann–Schlingemann–Werner; Bény–Oreshkov) diz, em palavras: se $\mathcal N^c$ está $\varepsilon$-perto de um canal constante, existe recuperação com erro $O(\sqrt\varepsilon)$. A prova usa **unicidade de Stinespring/Uhlmann** e normas de traço/diamante; nada disso existe no Mathlib. Esta seção prova a parte **puramente algébrica**, que é o alicerce: a equivalência entre "complemento quase constante" e "Knill–Laflamme quase satisfeito".

**Definições.** Seja $\omega=\omega^\dagger$ em $E$. Defeito de cegueira e defeito de Knill–Laflamme:
$$D_C(\rho)=\mathcal N^c(\rho)-\operatorname{Tr}(\rho)\,\omega,\qquad D_{KL}(Y)=V^\dagger(\mathbb 1\otimes Y)V-\operatorname{Tr}(Y\omega)\,\mathbb 1 .$$
Norma de Hilbert–Schmidt (Frobenius) $\lVert A\rVert_F=\sqrt{\operatorname{Tr}A^\dagger A}$ (`hsNorm`). `ApproxBlind V ω ε`: $\lVert D_C(\rho)\rVert_F\le\varepsilon\lVert\rho\rVert_F\ \forall\rho$. `ApproxKL V ω ε`: $\lVert D_{KL}(Y)\rVert_F\le\varepsilon\lVert Y\rVert_F\ \forall Y$.

| ID | Enunciado | Lean | Etiqueta |
|---|---|---|---|
| AK1 | $\operatorname{Tr}(Y^\dagger D_C(\rho))=\operatorname{Tr}(D_{KL}(Y)^\dagger\rho)$ (adjunção, precisa $\omega^\dagger=\omega$) | `defect_adjoint` | `THEOREM` |
| AK2 | $\varepsilon\ge0$: `ApproxBlind V ω ε` ⇔ `ApproxKL V ω ε` | `approxBlind_iff_approxKL` | `THEOREM` |
| AK2′ | **sem** $\omega^\dagger=\omega$: $\operatorname{Tr}(Y^\dagger D_C(\rho))=\operatorname{Tr}(\rho\,D_{KL}(Y^\dagger))$ e `ApproxBlind V ω ε` ⇔ `ApproxKL V ω ε` (qualquer $\omega$) | `defect_adjoint'`, `hsNorm_conjTranspose`, `approxBlind_iff_approxKL'` | `THEOREM` |
| AK3 | `ApproxBlind V ω 0` ⇔ `IsBlind V ω` | `approxBlind_zero_iff` | `THEOREM` |
| AK0 | $\operatorname{Tr}(A^\dagger B)=\langle A,B\rangle$ (Cauchy–Schwarz) | `trace_conjTranspose_mul_eq_inner`, `norm_trace_conjTranspose_mul_le` | `THEOREM` |

**Prova de AK1.** Por CH2 (`trace_mul_chanC`), $\operatorname{Tr}(Y^\dagger\mathcal N^c(\rho))=\operatorname{Tr}(\rho\,V^\dagger(\mathbb 1\otimes Y^\dagger)V)=\operatorname{Tr}((V^\dagger(\mathbb 1\otimes Y)V)^\dagger\rho)$, pois $(\mathbb 1\otimes Y)^\dagger=\mathbb 1\otimes Y^\dagger$. O termo constante: $\operatorname{Tr}(Y^\dagger\operatorname{Tr}(\rho)\omega)=\operatorname{Tr}(\rho)\operatorname{Tr}(Y^\dagger\omega)$ e $\overline{\operatorname{Tr}(Y\omega)}=\operatorname{Tr}(\omega^\dagger Y^\dagger)=\operatorname{Tr}(Y^\dagger\omega)$ (usa $\omega^\dagger=\omega$).

**Prova de AK2 (⇐; a outra direção é simétrica).** Fixe $\rho$ e $X=D_C(\rho)$. Por AK1 com $Y=X$: $\lVert X\rVert_F^2=\operatorname{Tr}(X^\dagger X)=\operatorname{Tr}(D_{KL}(X)^\dagger\rho)\le\lVert D_{KL}(X)\rVert_F\lVert\rho\rVert_F\le\varepsilon\lVert X\rVert_F\lVert\rho\rVert_F$ (Cauchy–Schwarz e hipótese). Se $\lVert X\rVert_F>0$, divida por ele; se $=0$ é trivial.

**Leitura física.** "O ambiente aprende pouco" (complemento quase constante) e "os operadores do ambiente quase não se distinguem no código" (KL aproximado) são **a mesma condição**, com a **mesma** constante $\varepsilon$ — é a versão quantitativa do Teorema 1(2)⇔KL (BL1–BL3). O espelho numérico (`hs_defect_norms`, `test_hs_duality_*`) verifica diretamente a adjunção AK1 (as matrizes dos superoperadores nas bases de unidades matriciais satisfazem $M_{KL}=M_C^\dagger$ para $\omega$ hermitiana, e **não** para $\omega$ não hermitiana) e que as normas de operador HS→HS coincidem, em isometrias de Haar. **Este $\varepsilon$ é o da norma HS→HS; não é comparável diretamente ao $\varepsilon$ (diamante) de KSW/Bény–Oreshkov.**

**Limitações (leia antes de citar).**
* A norma é a de **Frobenius**, não a de **traço**/diamante. Elas se relacionam por $\lVert X\rVert_F\le\lVert X\rVert_1\le\sqrt{d}\,\lVert X\rVert_F$, então **converter perde um fator $\sqrt d$** (informalmente, não provado aqui): de HS→HS para traço→traço perde-se $\sqrt{|E|}$ (a dimensão de saída); para a norma diamante, $\sqrt{|E|\,|L|}$; no sentido inverso, $\sqrt{|L|}$. Nada aqui é uma cota em traço.
* A hipótese $\omega^\dagger=\omega$ é usada em AK1/AK2, mas **AK2′ a elimina**: trocando $Y\mapsto Y^\dagger$ a adjunção vira $\operatorname{Tr}(Y^\dagger D_C(\rho))=\operatorname{Tr}(\rho\,D_{KL}(Y^\dagger))$ (prova: CH2 e $\operatorname{Tr}(Y^\dagger\omega)\operatorname{Tr}\rho=\operatorname{Tr}(\rho\,\operatorname{Tr}(Y^\dagger\omega)\mathbb 1)$), e Cauchy–Schwarz com $\lVert A^\dagger\rVert_F=\lVert A\rVert_F$ dá a mesma $\varepsilon$. A adjunção AK1 em si (matrizes $M_{KL}=M_C^\dagger$) **continua falsa** para $\omega$ não hermitiana (teste numérico); o que vale é a igualdade das normas. Isso importa fisicamente: em um buraco negro $d$ é exponencialmente grande.
* **Não** há recuperação aproximada nesta seção; uma versão em HS (pelo canal dual, com constantes dependentes de $|E|$) está em §6.14. A fase 2 em traço (Uhlmann) **não** foi feita. O que o Mathlib oferece para ela (e o que falta: norma de traço, SVD matricial, fidelidade) está em `docs/auditoria_mathlib_fase2.md`.
* $\omega$ foi tomado hermitiana como hipótese; não provei que a melhor $\omega$ é $\mathcal N^c(\mathbb 1/l)$ nem otimizei $\varepsilon$ em $\omega$.

### 6.13 Modelo discreto de evaporação — `Horizon/Quantum/Evaporation.lean`, `Horizon/Codes/EvaporacaoCincoQubits.lean`

**Modelo.** Após $t$ passos o estado é $V_t:L\to R_t\otimes B_t$ (isometria; $R_t$ = radiação já emitida, $B_t$ = buraco negro restante, que faz o papel do "ambiente" $E$ da seção 6). Um passo aplica uma isometria $U:B_t\to R'\otimes B_{t+1}$ (um quantum emitido $R'$ e o buraco negro que sobra):
$$V_{t+1}=(\mathbb 1_{R_t}\otimes U)\,V_t:\ L\to(R_t\otimes R')\otimes B_{t+1}.$$
Em Lean: `stepV V U`, `stepU U` (a isometria $\mathbb 1\otimes U$), `emitK U j` (os operadores de Kraus $(K_j)_{ba}=U_{(j,b),a}$ do canal $B_t\to B_{t+1}$ que descarta o quantum emitido).

| ID | Enunciado | Lean | Etiqueta |
|---|---|---|---|
| EV0 | $V_{t+1}=(\mathbb 1\otimes U)V_t$ | `stepV_eq` | `THEOREM` |
| EV1 | $\mathcal N^c_{t+1}(\rho)=\sum_jK_j\,\mathcal N^c_t(\rho)\,K_j^\dagger$ (o complemento evolui pelo canal de emissão) | `chanC_step` | `THEOREM` |
| EV2 | se $\mathcal N_t^c$ é cego com resíduo $\omega$, então $\mathcal N_{t+1}^c$ é cego com resíduo $\sum_jK_j\omega K_j^\dagger$ | `blind_step` | `THEOREM` |
| EV3 | $U^\dagger U=\mathbb 1\Rightarrow V_{t+1}$ é isometria | `stepU_gram`, `stepV_isometry` | `THEOREM` |
| EV4 | com $V_t$, $U$ isometrias: cego em $t$ ⇒ recuperação exata em $t+1$ (a informação **permanece** recuperável) | `recovery_persists` | `THEOREM` |
| ET1 | no $[[5,1,3]]$ com $R_t$ = primeiros $t$ qubits: $B_t$ cego $\iff t\ge3$ | `five_qubit_timeline` | `THEOREM` |
| ET2 | cada corte é isometria; o qubit lógico é exatamente recuperável de $R_t$ $\iff t\ge3$ (ET1 + isometria + Teorema 1) | `fiveCut_isometry`, `five_qubit_recovery_timeline` | `THEOREM` |
| ET3 | **o corte $t{+}1$ é o passo de evaporação do corte $t$**: $\mathrm{stepV}(V_{\rho,2n},U_n)_{((i,j),b),m}=V_{2\rho,n}\big((j+2i,b),m\big)$, com $U_n$ a reindexação $a=b+nj$ (isometria) | `emitU`, `emitU_isometry`, `splitInt_emit`, `stepV_fiveV` | `THEOREM` |

**Prova de EV1.** $\mathcal N^c_{t+1}(\rho)=\operatorname{Tr}_{R_t R'}\big[(\mathbb 1\otimes U)V\rho V^\dagger(\mathbb 1\otimes U)^\dagger\big]$. Como $\mathbb 1_{R_t}\otimes U$ age só em $B_t$, o traço em $R_t$ passa por dentro: $\operatorname{Tr}_{R_t}$ dá $\mathcal N^c_t(\rho)$, e o que resta é $\operatorname{Tr}_{R'}[U\,\mathcal N_t^c(\rho)\,U^\dagger]=\sum_jK_j\mathcal N_t^c(\rho)K_j^\dagger$. EV2 segue: $\mathcal N^c_t(\rho)=\operatorname{Tr}(\rho)\omega$ e linearidade. EV4 é EV2 + EV3 + Teorema 1 (cego ⇒ recuperável).

**Legenda de ET3.** $V_{\rho,\varepsilon}$ = `fiveV ρ ε` (o código particionado, $x=a+\varepsilon i$, $i\in R$, $a\in B$); $n$ = dimensão de $B_{t+1}$ (então $\varepsilon=2n$); $U_n$ = `emitU n`, $(U_n)_{(j,b),a}=[a=b+nj]$ ($j$ = qubit emitido, bit mais significativo de $a$); $j+2i$ = índice de $R_{t+1}$ (o qubit emitido é o bit menos significativo).

**Prova de ET3.** (i) $U_n^\dagger U_n=\mathbb 1$: $a\mapsto(\lfloor a/n\rfloor,a\bmod n)$ é bijeção $\{0..2n{-}1\}\to\{0,1\}\times\{0..n{-}1\}$ (`Nat.div_add_mod`), logo $\sum_{(j,b)}[a=b+nj][a'=b+nj]=\delta_{aa'}$; para $n=0$ o tipo é vazio. (ii) $\mathrm{stepV}(V,U)_{((i,j),b),m}=\sum_aU_{(j,b),a}V_{(i,a),m}$ colapsa no único $a=b+nj$ (`Finset.sum_eq_single`). (iii) $V_{\rho,2n}((i,b+nj),m)$ usa $x=(b+nj)+2n\,i=b+n(j+2i)$, que é o índice de $V_{2\rho,n}((j+2i,b),m)$ (`splitInt_emit`, `ring`).

**ET1** é decidível: `blind_iff_gramScalar` reduz "existe $\omega$ cego" ao critério de Gram escalar (Knill–Laflamme) e `fin_cases t <;> decide` percorre os 6 cortes.

![Figura 4](figuras/fig4_evaporation_timeline.png)

**Figura 4.** Código $[[5,1,3]]$ com $L'$ maximamente emaranhado ao qubit lógico. (a) $S(R_t)$ e $S(L'R_t)$: curva de Page em degrau (exata, $N=1$, sem barras de erro: cálculo determinístico). (b) $I(L':R_t)=S(L')+S(R_t)-S(L'R_t)$ salta de $0$ para $2$ bits em $t=3$ (guia vertical é visual). Coerente com ET1 (`five_qubit_timeline`, `test_five_qubit_timeline_page_step`) e EV1 (`test_evaporation_step_commutes_with_complementary_channel`).

**Leitura física.** A "curva de Page" aparece como uma transição de fase da cegueira do complemento: enquanto o buraco negro restante $B_t$ é grande, $R_t$ não sabe nada ($I=0$); quando $B_t$ fica pequeno o bastante, $B_t$ fica cego e $R_t$ reconstrói tudo. EV2/EV4 dizem que, uma vez cego, **continua** cego após cada emissão (por indução em EV2 para vários passos — a indução **não** foi formalizada). No modelo, $U$ age só em $B_t$ (sem interação com a radiação já emitida), então EV2 é puro processamento de dados.

**Limitações (leia antes de citar).**
* ET2 fecha a lacuna "cegueira vs. recuperabilidade" para os 6 cortes. Continuam **não** formalizadas: a indução de EV2 em vários passos.
* ET3 vale para todo $\rho,n$ com $\rho\cdot2n=32$ (o corte $t$ é $\rho=2^t$, $n=2^{4-t}$); **não** reescrevi a igualdade como equação de matrizes para os 5 cortes (o ajuste de tipos `Fin (2*2^(4-t))` vs `Fin (2^(5-t))` é por instanciação, não feito). A identificação vale **entrada a entrada**, com o qubit emitido sendo o menos significativo do novo $R$. Só **cortes de cauda** do $[[5,1,3]]$ foram decididos. Tampouco o "qubit emitido" é aleatório: aqui a ordem dos qubits é fixa.
* EV2/EV4 são sobre cegueira **exata**. Para isometrias de Haar a cegueira é só **aproximada** (seção 6.12, fase 2 pendente); a curva de Haar é o modelo `MODEL` da seção 7.1.
* A entropia de Page, $I(L':R_t)$ e as figuras são `MODEL`/numéricas; a entropia **não** foi formalizada em Lean.
* Em ET1 a "transição" em $t=3$ é uma propriedade deste código (distância 3), não uma previsão para buracos negros reais.

### 6.14 Recuperação aproximada pelo canal dual (HS) — `Horizon/Quantum/ApproxRecovery.lean`

**Ideia.** Em vez do mapa de Petz (que exige $\mathcal N(\sigma)^{-1/2}$, cuja perturbação precisa de gap espectral), usa-se o **canal dual** $\mathcal N^\dagger(Y)=\sum_aK_a^\dagger YK_a$. Com Gram exato $K_p^\dagger K_q=\omega_{qp}\mathbb 1$:
$$\mathcal N^\dagger\mathcal N(\rho)=\sum_{a,b}K_a^\dagger K_b\,\rho\,K_b^\dagger K_a=\sum_{a,b}|\omega_{ba}|^2\rho=\lVert\omega\rVert_F^2\,\rho .$$
Nenhuma raiz inversa: o recuperador é $\tau^{-1}\mathcal N^\dagger$, $\tau=\lVert\omega\rVert_F^2$.

| ID | Enunciado | Lean | Etiqueta |
|---|---|---|---|
| DR1 | $K_a^\dagger K_b=\omega_{ba}\mathbb 1+D_{KL}(E_{ab})$ (matriz-unidade $E_{ab}$) | `gram_eq_defect` | `THEOREM` |
| DR2 | `ApproxKL V ω ε` $\Rightarrow\ \lVert\mathcal N^\dagger\mathcal N(\rho)-\tau\rho\rVert_F\le(2S\varepsilon+\lvert E\rvert^2\varepsilon^2)\lVert\rho\rVert_F$, $S=\sum_{ij}\lvert\omega_{ij}\rvert$ | `dual_recovery_approx` | `THEOREM` |
| DR3 | $\varepsilon=0\Rightarrow\mathcal N^\dagger\mathcal N=\tau\,\mathrm{id}$ | `dual_recovery_exact` | `THEOREM` |
| DR4 | $\tau>0$: $\lVert\tau^{-1}\mathcal N^\dagger\mathcal N(\rho)-\rho\rVert_F\le\frac{2S\varepsilon+\lvert E\rvert^2\varepsilon^2}{\tau}\lVert\rho\rVert_F$ | `dual_recovery_scaled` | `THEOREM` |
| DR5 | **cota refinada, independente de $\lvert E\rvert$** (qualquer $\omega$, $\varepsilon\ge0$): $\lVert\mathcal N^\dagger\mathcal N(\rho)-\tau\rho\rVert_F\le(2\varepsilon\lVert\omega\rVert_F+\lvert L\rvert^2\varepsilon^2)\lVert\rho\rVert_F$ | `dual_recovery_approx'`, `sum_defectKL_sq_le`, `defect_entry_swap` (via `defect_adjoint'`), `defectKL_sum`, `conjTranspose_eq_sum_single`, `term_expand` | `THEOREM` |
| DR6 | **termo linear separado** (qualquer $\omega$): $\lVert\mathcal N^\dagger\mathcal N(\rho)-\tau\rho\rVert_F\le(2\delta+\lvert L\rvert^2\varepsilon^2)\lVert\rho\rVert_F$, $\delta=\lVert D_{KL}(\omega^\dagger)\rVert_F$; DR5 é o corolário $\delta\le\varepsilon\lVert\omega\rVert_F$ | `dual_recovery_approx_split` (e `dual_recovery_approx'` como corolário) | `THEOREM` |
| DR7 | $c\,\mathcal N^\dagger$ preserva traço $\iff c\,\mathcal N(\mathbb 1_L)=\mathbb 1_R$; condição necessária $c\lvert L\rvert=\lvert R\rvert$ (com $c=\tau^{-1}$: $\lvert L\rvert=\tau\lvert R\rvert$) | `trace_dualChan`, `trace_chan_one`, `dual_tp_iff`, `dual_tp_card` | `THEOREM` |
| DR0 | submultiplicatividade HS, desigualdade triangular, homogeneidade, $\lVert\cdot\rVert_F$ = norma de Frobenius do Mathlib | `hsNorm_mul_le`, `hsNorm_add_le`, `hsNorm_smul`, `hsNorm_sum_le`, `hsNorm_eq_frobenius` | `THEOREM` |

**Prova de DR2.** Pela expansão acima, com $G_{ab}=K_a^\dagger K_b=z\mathbb 1+\Delta$, $z=\omega_{ba}$, $\Delta=D_{KL}(E_{ab})$ e $\lVert\Delta\rVert_F\le\varepsilon\lVert E_{ab}\rVert_F=\varepsilon$ (`hsNorm_single`):
$$G\rho G^\dagger-\lvert z\rvert^2\rho=z\,\rho\Delta^\dagger+\bar z\,\Delta\rho+\Delta\rho\Delta^\dagger .$$
Por $\lVert AB\rVert_F\le\lVert A\rVert_F\lVert B\rVert_F$ e $\lVert\Delta^\dagger\rVert_F=\lVert\Delta\rVert_F$, a parcela tem norma $\le(2\lvert z\rvert\varepsilon+\varepsilon^2)\lVert\rho\rVert_F$ (`term_bound`). Somando em $(a,b)$ (triangular) e usando $\sum_{a,b}\lvert\omega_{ba}\rvert^2=\lVert\omega\rVert_F^2$ (`hsNorm_sq`) sai DR2. DR4 divide por $\tau$.

**Prova de DR5.** Dois ganhos sobre DR2. (i) *Termo de 1ª ordem*: por linearidade de $D_{KL}$ e $\omega^\dagger=\sum_{a,b}\overline{\omega_{ba}}E_{ab}$ (`conjTranspose_eq_sum_single`, `defectKL_sum`), $\sum_{a,b}\overline{\omega_{ba}}\,\Delta_{ab}=D_{KL}(\omega^\dagger)$, de modo que a soma dos termos lineares é $\rho\,D_{KL}(\omega^\dagger)^\dagger+D_{KL}(\omega^\dagger)\rho$, de norma $\le2\varepsilon\lVert\omega\rVert_F\lVert\rho\rVert_F$ (em vez de $2S\varepsilon$, com $S\le\lvert E\rvert\lVert\omega\rVert_F$). (ii) *Termo de 2ª ordem*: $\lVert\sum_{a,b}\Delta_{ab}\rho\Delta_{ab}^\dagger\rVert_F\le\big(\sum_{a,b}\lVert\Delta_{ab}\rVert_F^2\big)\lVert\rho\rVert_F$ e, por **Parseval nas matrizes-unidade**, $\sum_{a,b}\lVert D_{KL}(E_{ab})\rVert_F^2=\sum_{m,n}\lVert D_C(E_{mn})\rVert_F^2\le\lvert L\rvert^2\varepsilon^2$: a identidade vem de (índices trocados, sem conjugação) (`defect_entry_swap`, a adjunção AK2′ sem hipótese sobre $\omega$: $D_C(E_{mn})_{ab}=D_{KL}(E_{ba})_{nm}$) e da dualidade AK2′ ($\varepsilon$-cego $\Leftrightarrow$ $\varepsilon$-KL, qualquer $\omega$). Troca-se $\lvert E\rvert^2$ por $\lvert L\rvert^2$, que é pequeno no regime físico ($\lvert L\rvert\ll\lvert E\rvert$).

**Evidência numérica** (`dual_recovery_table(2, (2, 4), (16, 32, 64, 128), 10, 2026)`, que usa `dual_recovery_check`; Haar, $\lvert L\rvert=2$, $\omega=\mathcal N^c(\mathbb 1/\lvert L\rvert)$, $N=10$, semente 2026, média ± desvio-padrão amostral): erro real $\lVert\tau^{-1}\mathcal N^\dagger\mathcal N-\mathrm{id}\rVert_{HS\to HS}$ e cota de DR4.

| $\lvert E\rvert$ | $\lvert R\rvert$ | erro real | cota DR4 | razão mínima cota/erro |
|---|---|---|---|---|
| 2 | 16 | $0{,}174\pm0{,}064$ | $2{,}36\pm0{,}51$ | 9,8 |
| 2 | 32 | $0{,}084\pm0{,}040$ | $1{,}31\pm0{,}50$ | 11,9 |
| 2 | 64 | $0{,}051\pm0{,}024$ | $0{,}98\pm0{,}34$ | 16,2 |
| 2 | 128 | $0{,}023\pm0{,}011$ | $0{,}51\pm0{,}17$ | 17,7 |
| 4 | 16 | $0{,}331\pm0{,}058$ | $8{,}20\pm1{,}30$ | 22,2 |
| 4 | 32 | $0{,}178\pm0{,}030$ | $4{,}86\pm0{,}74$ | 23,1 |
| 4 | 64 | $0{,}086\pm0{,}016$ | $2{,}95\pm0{,}62$ | 28,9 |
| 4 | 128 | $0{,}046\pm0{,}012$ | $1{,}69\pm0{,}34$ | 29,9 |

No $[[5,1,3]]$ com 2 qubits no ambiente ($\dim E=4$, cego exato): erro $=0$ e $\varepsilon=0$ (DR3).

Cota refinada DR5 sobre as **mesmas** realizações (média ± desvio-padrão amostral, $N=10$; razão mínima cota/erro entre parênteses):

| $\lvert E\rvert$ | $\lvert R\rvert$ | cota DR5 |
|---|---|---|
| 2 | 16 | $1{,}80\pm0{,}43$ (7,6) |
| 2 | 32 | $0{,}97\pm0{,}40$ (8,5) |
| 2 | 64 | $0{,}74\pm0{,}27$ (12,0) |
| 2 | 128 | $0{,}37\pm0{,}13$ (12,4) |
| 4 | 16 | $2{,}38\pm0{,}36$ (6,3) |
| 4 | 32 | $1{,}51\pm0{,}22$ (7,1) |
| 4 | 64 | $0{,}96\pm0{,}17$ (9,8) |
| 4 | 128 | $0{,}60\pm0{,}11$ (10,6) |

DR5 é até $\sim3\times$ mais justa que DR4 em $\lvert E\rvert=4$ e ainda frouxa por $6$–$12\times$.

**O termo linear é pequeno (DR6).** `dual_recovery_split` mede $\delta=\lVert D_{KL}(\omega^\dagger)\rVert_F$ para as **mesmas** realizações (Haar, $\lvert L\rvert=2$, $N=10$, semente 2026, média ± desvio-padrão amostral):

| $\lvert E\rvert$ | $\lvert R\rvert$ | $\delta$ | $\varepsilon\lVert\omega\rVert_F$ (cota usada em DR5) | cota DR6 | razão mín. DR6/erro |
|---|---|---|---|---|---|
| 2 | 16 | $0{,}023\pm0{,}013$ | $0{,}240$ | $0{,}96\pm0{,}29$ | 4,4 |
| 2 | 32 | $0{,}013\pm0{,}007$ | $0{,}151$ | $0{,}43\pm0{,}23$ | 3,1 |
| 2 | 64 | $0{,}0064\pm0{,}0027$ | $0{,}122$ | $0{,}28\pm0{,}15$ | 4,1 |
| 2 | 128 | $0{,}0039\pm0{,}0024$ | $0{,}071$ | $0{,}10\pm0{,}05$ | 3,2 |
| 4 | 16 | $0{,}017\pm0{,}005$ | $0{,}157$ | $1{,}38\pm0{,}25$ | 3,6 |
| 4 | 32 | $0{,}0071\pm0{,}0035$ | $0{,}108$ | $0{,}74\pm0{,}14$ | 3,4 |
| 4 | 64 | $0{,}0041\pm0{,}0020$ | $0{,}078$ | $0{,}40\pm0{,}09$ | 4,0 |
| 4 | 128 | $0{,}0017\pm0{,}0009$ | $0{,}053$ | $0{,}19\pm0{,}05$ | 3,3 |

Inclinações log–log em $\lvert R\rvert$ (ajuste empírico sobre 4 pontos, **não** derivação): $\delta$: $-0{,}88$ ($\lvert E\rvert=2$) e $-1{,}08$ ($\lvert E\rvert=4$); erro real: $-0{,}96$ e $-0{,}96$; cota DR6: $-1{,}03$ e $-0{,}94$. Ou seja, $\delta\sim\lvert R\rvert^{-1}\sim\varepsilon^2$: o termo linear é de **segunda ordem** em $\varepsilon$, e a frouxidão de DR4/DR5 vinha de limitar $\delta$ por $\varepsilon\lVert\omega\rVert_F$. Com $\delta$ medido, a cota fica a só **3–4×** do erro real e com o mesmo expoente.

**O recuperador dual quase nunca é um canal (DR7).** $\mathrm{Tr}\,\mathcal N^\dagger(X)=\mathrm{Tr}\big(\mathcal N(\mathbb 1_L)X\big)$ (ciclicidade do traço nos operadores de Kraus), logo $\tau^{-1}\mathcal N^\dagger$ — que é completamente positivo por construção (Kraus $\tau^{-1/2}K_a^\dagger$) — preserva traço **se e somente se** $\mathcal N(\mathbb 1_L)=\tau\,\mathbb 1_R$, e tomando o traço disso (usando $\mathrm{Tr}\,\mathcal N(\mathbb 1_L)=\lvert L\rvert$ para $V$ isometria) sai a condição necessária $\lvert L\rvert=\tau\lvert R\rvert$, com $\tau=\lVert\omega\rVert_F^2\le1$ para $\omega$ estado. Numericamente (`dual_tp_defect`; $\lVert\tau^{-1}\mathcal N(\mathbb 1)-\mathbb 1\rVert_F$): $[[5,1,3]]$ com 2 qubits no ambiente: $0$ (aqui $\tau^{-1}\mathcal N^\dagger$ **é** um canal, $\tau=1/4$, $\lvert R\rvert=8$, $\lvert L\rvert=2$); $[[5,1,3]]$ com 1 qubit no ambiente: $3{,}46$ — **recuperação exata ($\mathcal N^\dagger\mathcal N=\tau\,\mathrm{id}$) mas não TP** ($\tau=1/2$, $\lvert R\rvert=16$); Haar ($\lvert L\rvert=2$, $\lvert R\rvert=16,64,128$): $3{,}5$; $7{,}5$; $11{,}1$ (cinco realizações cada, só ordem de grandeza). Conclusão: DR2–DR6 são garantias de **inversão aproximada por um mapa CP**, não de recuperação por um canal; chegar a um canal exige corrigir $\tau^{-1}\mathcal N(\mathbb 1)\ne\mathbb 1$ — que é exatamente o que o fator $\mathcal N(\sigma)^{-1/2}$ do mapa de Petz faz (§6.8).

**Importante:** DR6 é **teorema** (para $\delta$ qualquer), mas "$\delta\sim\varepsilon^2$" é **observação numérica** em Haar, **não** teorema; a hipótese ($\varepsilon$-KL) sozinha só dá $\delta\le\varepsilon\lVert\omega\rVert_F$. Explicação (dedução curta no papel, sem Lean): se $V$ é isometria e $\operatorname{Tr}\omega=1$, então $D_{KL}(\mathbb 1)=(1-\operatorname{Tr}\omega)\mathbb 1=0$; por linearidade $D_{KL}(\omega^\dagger)=D_{KL}(\omega^\dagger-\mathbb 1/\lvert E\rvert)$ e $\delta\le\varepsilon\,\lVert\omega-\mathbb 1/\lvert E\rvert\rVert_F$. O termo linear é pequeno quando $\omega$ é **quase plano**, o que ocorre em Haar mas não em geral. Que esse desvio seja $O(\varepsilon)$ em Haar segue sem prova; um teorema precisaria de uma hipótese adicional sobre $V$ (por exemplo, um decaimento do defeito na direção específica $\omega^\dagger$) que a cegueira aproximada isolada não fornece.

**Leitura física.** Para Haar o erro real da tabela cai aproximadamente como $\lvert R\rvert^{-1}$ (inclinação log–log $\approx-0{,}96$ nos dois valores de $\lvert E\rvert$, ajuste empírico sobre 4 pontos), isto é, como $\varepsilon^2$ (já que $\varepsilon_{\rm HS}\sim\lvert R\rvert^{-1/2}$, §7.7), e não como $\varepsilon$; a cota de DR4 é linear em $\varepsilon$ no termo dominante e por isso é **válida mas frouxa por 10–30×**, razão que cresce com $\lvert R\rvert$ e com $\lvert E\rvert$. A cota de 1ª ordem mais apertada ($2\sqrt\tau\,\varepsilon$ no lugar de $2S\varepsilon$) é DR5. Isto é uma garantia **quantitativa e formal** de que cegueira aproximada ($\varepsilon$ pequeno) dá recuperação aproximada, sem Uhlmann.

**Limitações (leia antes de citar).**
* A norma é **HS→HS**, não traço/diamante; o erro real medido é a norma de operador HS→HS do mapa $\rho\mapsto\tau^{-1}\mathcal N^\dagger\mathcal N(\rho)-\rho$, **não** a infidelidade de emaranhamento, e não foi convertido para traço (perde-se $\sqrt d$, §6.12).
* O recuperador $\tau^{-1}\mathcal N^\dagger$ é **completamente positivo mas não é trace-preserving** em geral; DR7 dá a condição exata ($\mathcal N(\mathbb 1_L)=\tau\mathbb 1_R$) e contraexemplo numérico. **Não** foi provado que existe um recuperador CPTP com erro $O(\varepsilon)$ nem $O(\sqrt\varepsilon)$; isso continua dependendo de Uhlmann/Petz.
* As constantes de DR2/DR4 dependem de $\lvert E\rvert$; **DR5 não** (depende de $\lvert L\rvert$; vale para qualquer $\omega$), mas ainda é HS→HS e só é útil se $\lvert L\rvert\varepsilon\ll\tau^{1/2}$ aproximadamente. Não comparei formalmente com KSW/Bény–Oreshkov (estas usam outras normas; a expectativa é que sejam mais fortes, mas isso é opinião).
* A complete positividade de $\tau^{-1}\mathcal N^\dagger$ é evidente pela forma de Kraus, mas **não** foi enunciada em Lean.
* $\tau=\lVert\omega\rVert_F^2$ é a pureza de $\omega$ quando $\omega$ é estado (então $\tau\ge1/\lvert E\rvert$); com $\omega$ geral $\tau$ pode ser 0 (e DR4 não se aplica).

### 6.15 Cegueira aproximada sob emissão — `Horizon/Quantum/ApproxEvaporation.lean`

**Pergunta.** A §6.13 mostra que a cegueira *exata* persiste num passo de evaporação (`blind_step`). Se o complemento só é $\varepsilon$-cego em HS, o que sobra depois de emitir um qubit/modo?

**Enunciado (`approxBlind_step`).** Seja $V$ com `ApproxBlind V ω ε` e $U:E\to R'\otimes E'$ com $U^\dagger U=\mathbb 1$. Então `stepV V U` é `ApproxBlind` com resíduo $\omega'=\sum_j K_j\,\omega\,K_j^\dagger$ e constante $\lvert E\rvert\,\varepsilon$, onde $K_j=$ `emitK U j` são os operadores de Kraus de emissão, $(K_j)_{ba}=U_{(j,b),a}$.

**Legenda.** $D_C(\rho)=\mathcal N^c(\rho)-\operatorname{Tr}(\rho)\,\omega$ (defeito de cegueira); $\lVert\cdot\rVert_F$ = HS.

**Prova.**
1. (`defectC_step`) De `chanC_step`, $\mathcal N^c_{\rm novo}(\rho)=\sum_j K_j\,\mathcal N^c(\rho)\,K_j^\dagger$; subtraindo $\operatorname{Tr}(\rho)\,\omega'=\sum_j K_j(\operatorname{Tr}(\rho)\omega)K_j^\dagger$ sai $D_C^{\rm novo}(\rho)=\sum_j K_j D_C(\rho)K_j^\dagger$: o defeito evolui pelo **mesmo** canal que o resíduo.
2. (`hsNorm_kraus_sum_le`) Desigualdade triangular e $\lVert ABC\rVert_F\le\lVert A\rVert_F\lVert B\rVert_F\lVert C\rVert_F$ (com $\lVert K^\dagger\rVert_F=\lVert K\rVert_F$): $\lVert\sum_j K_jXK_j^\dagger\rVert_F\le(\sum_j\lVert K_j\rVert_F^2)\lVert X\rVert_F$.
3. (`sum_hsNorm_emitK_sq`) $\sum_j\lVert K_j\rVert_F^2=\sum_{j,b,a}\lvert U_{(j,b),a}\rvert^2=\sum_a (U^\dagger U)_{aa}=\lvert E\rvert$.
4. Juntando: $\lVert D_C^{\rm novo}(\rho)\rVert_F\le\lvert E\rvert\varepsilon\lVert\rho\rVert_F$.

**Leitura física.** A cegueira aproximada **não é destruída de forma descontrolada** pela emissão; $\varepsilon=0$ recupera `blind_step`.

**Segunda cota, $\sqrt{\lvert R'\rvert}$ (`approxBlind_step_sqrt`).** O canal de emissão é o traço parcial sobre $R'$ de $UXU^\dagger$: $\Phi(X)=\operatorname{Tr}_{R'}(UXU^\dagger)=\sum_jB_j$, com $B_j$ o bloco diagonal $j$ de $Y=UXU^\dagger$ (`emitK_conj_eq_block`: $K_jXK_j^\dagger=B_j$). Passos: (i) $\lVert Y\rVert_F=\lVert X\rVert_F$ porque $U^\dagger U=\mathbb 1$ (`hsNorm_isometry_conj`: $\operatorname{Tr}(Y^\dagger Y)=\operatorname{Tr}(UX^\dagger XU^\dagger)=\operatorname{Tr}(X^\dagger X\,U^\dagger U)=\operatorname{Tr}(X^\dagger X)$ por ciclicidade); (ii) $\lVert\sum_jB_j\rVert_F\le\sum_j\lVert B_j\rVert_F\le\sqrt{\lvert R'\rvert}\,(\sum_j\lVert B_j\rVert_F^2)^{1/2}$ (Cauchy–Schwarz); (iii) $\sum_j\lVert B_j\rVert_F^2\le\lVert Y\rVert_F^2$ (blocos diagonais são subconjunto das entradas). Logo $\varepsilon'\le\sqrt{\lvert R'\rvert}\,\varepsilon$ (`hsNorm_kraus_sum_le_sqrt`), **independente de $\lvert E\rvert$**: vale a menor entre $\lvert E\rvert$ e $\sqrt{\lvert R'\rvert}$. **Saturação (argumento direto, sem Lean).** Se $U$ é unitária ($\lvert E\rvert=\lvert R'\rvert\lvert E'\rvert$) com $\lvert E'\rvert\ge2$, tome $Z$ de traço nulo em $E'$, $Y=\mathbb 1_{R'}\otimes Z$ e $X=U^\dagger YU$ (traço nulo). Então $\Phi(X)=\operatorname{Tr}_{R'}Y=\lvert R'\rvert Z$ e $\lVert X\rVert_F=\sqrt{\lvert R'\rvert}\,\lVert Z\rVert_F$, razão exata $\sqrt{\lvert R'\rvert}$: a **constante do lema `hsNorm_kraus_sum_le_sqrt` é justa** para o operador $\Phi$ (restrito a traço nulo). Isto **não** diz que $\varepsilon'/\varepsilon=\sqrt{\lvert R'\rvert}$ ocorre para algum $V$ concreto: precisaria de um defeito $D_C(\rho)$ alinhado com esse $X$. Confronto com a §7.12: a cota é justa para $\lvert R'\rvert=2$ (supremo numérico $\sqrt2$ em $\lvert E\rvert=4$), mas **não** para $\lvert R'\rvert=8$ com $\lvert E\rvert=4$ (numérico $\sqrt2$, cota $\sqrt8$) (a saturação acima exige $U$ unitária, e com $\lvert E\rvert<\lvert R'\rvert\lvert E'\rvert$ não vale). Para $\lvert E\rvert=2$ com $\lvert R'\rvert=2$ a cota dá $\sqrt2$ e o supremo numérico é $1$ (não justa).


**Dois passos (`approxBlind_step_two`).** Aplicar o teorema duas vezes: constante $\lvert E'\rvert\lvert E\rvert\varepsilon$, resíduo $\sum_j K'_j(\sum_k K_k\omega K_k^\dagger)K_j'^\dagger$ (corolário direto, sem prova nova).

**Limitações.** A constante $\lvert E\rvert$ é *pessimista* (usa só submultiplicatividade; não aproveita que o canal de emissão é trace-preserving e aqui age sobre um defeito de traço nulo). Itera mal: $k$ passos dão $\lvert E\rvert^k\varepsilon$ (ou $(\sqrt{\lvert R'\rvert})^k\varepsilon$ pela segunda cota) por estes argumentos. Norma HS, não traço. A saturação vale para o operador $\Phi$ (ver acima); um $V$ concreto que a atinge está na §7.15 (numérico).

### 6.16 Norma de traço por dualidade — `Horizon/Quantum/TraceNorm.lean`

**Motivação.** O Mathlib não tem norma de traço, e a definição usual ($\sum\sigma_i=\operatorname{Tr}\sqrt{A^\dagger A}$) exige SVD/cálculo funcional. Usamos a **forma dual**, válida para $A$ quadrada $n\times n$:
$$\lVert A\rVert_1:=\sup_{W\ \text{unitária}}\lvert\operatorname{Tr}(WA)\rvert\qquad(\texttt{traceNorm}).$$

**Resultados provados (sem `sorry`; axiomas padrão).**
| id | enunciado | Lean |
|---|---|---|
| TN1 | $\lvert\operatorname{Tr}(WA)\rvert\le\lVert A\rVert_1$ para $W$ unitária | `norm_trace_mul_le_traceNorm` |
| TN2 | $\lVert A+B\rVert_1\le\lVert A\rVert_1+\lVert B\rVert_1$ | `traceNorm_add_le` |
| TN3 | $\lVert cA\rVert_1=\lvert c\rvert\lVert A\rVert_1$, $\lVert A\rVert_1\ge0$ | `traceNorm_smul`, `traceNorm_nonneg` |
| TN4 | **$\lVert A\rVert_1\le\sqrt n\,\lVert A\rVert_F$** (conversão HS→traço) | `traceNorm_le_sqrt_card_mul_hsNorm` |
| TN5 | **definitude** $\lVert A\rVert_1=0\Leftrightarrow A=0$ ⇒ `traceNorm` é uma **norma** | `traceNorm_eq_zero_iff` (`householder`, `eq_zero_of_forall_trace_unitary`) |

**Prova de TN5.** Se $\operatorname{Tr}(WA)=0$ para toda unitária $W$: com $W=\mathbb 1$, $\operatorname{Tr}A=0$; com a reflexão de Householder $W_v=\mathbb 1-2vv^\dagger$ ($\lVert v\rVert=1$, unitária e hermitiana), $\operatorname{Tr}(W_vA)=\operatorname{Tr}A-2\,v^\dagger Av$, logo $v^\dagger Av=0$ para todo $v$ unitário, portanto (homogeneidade) para todo $v$; a identidade de polarização sobre $\mathbb C$ (`inner_map_self_eq_zero`) dá $A=0$.

**Provas.** TN1: `le_ciSup`, o conjunto $\{\lvert\operatorname{Tr}(WA)\rvert\}$ é limitado (TN4 abaixo). TN2: cada $\lvert\operatorname{Tr}(W(A+B))\rvert\le\lvert\operatorname{Tr}WA\rvert+\lvert\operatorname{Tr}WB\rvert\le\lVert A\rVert_1+\lVert B\rVert_1$ e passa-se ao sup (a desigualdade triangular, que é a parte difícil na definição por $\operatorname{Tr}\sqrt{A^\dagger A}$, é **trivial** aqui). TN3: $\le$ direto; $\ge$ aplicando $\le$ a $c^{-1}$ e $cA$ ($c\ne0$). TN4: Cauchy–Schwarz de HS, $\lvert\operatorname{Tr}(WA)\rvert=\lvert\langle W^\dagger,A\rangle\rvert\le\lVert W^\dagger\rVert_F\lVert A\rVert_F$, e $\lVert W^\dagger\rVert_F^2=\operatorname{Tr}(WW^\dagger)=n$ para $W$ unitária.

**Leitura física (heurística, `MODEL`; não decorre de TN1–TN4).** TN4 é a conversão HS→traço da §6.12/§7.8 **em Lean**, onde $n$ é a **dimensão da matriz** (para o complemento, $n=\lvert E\rvert$). Heuristicamente é esse fator $\sqrt{\lvert E\rvert}$ que faz a cegueira em HS ($\varepsilon\sim\lvert R\rvert^{-1/2}$) virar cota em traço só quando $\lvert R\rvert\gg\lvert E\rvert\lvert L\rvert$. A §7.16 mostra um código em que $\varepsilon_1\approx1$ contra $\sqrt{\lvert E\rvert}\,\varepsilon_{\rm HS}\approx1{,}41$, ou seja, cerca de $71\%$ do limite (cota inferior amostrada).

**O que NÃO está provado.** (i) ~~definitude~~ — **provada agora** (TN5, abaixo); (ii) $\lVert A\rVert_1=\operatorname{Tr}\sqrt{A^\dagger A}=\sum\sigma_i$; (iii) $\lVert A\rVert_F\le\lVert A\rVert_1$; (iv) Hölder $\lvert\operatorname{Tr}(AB)\rvert\le\lVert A\rVert_1\lVert B\rVert_{\rm op}$ e a relação com a norma diamante; (v) só matrizes **quadradas** (os operadores retangulares $V$ não entram diretamente). Ou seja, TN1–TN4 são os fatos necessários para *enunciar* garantias em traço, **não** a teoria completa.

### 6.17 Recuperação aproximada em norma de traço — `Horizon/Quantum/ApproxRecoveryTrace.lean`

**Enunciado (`dual_recovery_trace`).** Se `ApproxKL V ω ε` ($0\le\varepsilon$) e $\tau=\lVert\omega\rVert_F^2>0$, então, para todo $\rho$ ($L\times L$),
$$\Big\lVert\tau^{-1}\mathcal N^\dagger(\mathcal N(\rho))-\rho\Big\rVert_1\le\tau^{-1}\sqrt{\lvert L\rvert}\,\big(2\varepsilon\lVert\omega\rVert_F+\lvert L\rvert^2\varepsilon^2\big)\lVert\rho\rVert_F .$$
Caso exato (`dual_recovery_trace_exact`): $\varepsilon=0\Rightarrow$ erro em traço $=0$.

**Prova.** $\tau^{-1}\mathcal N^\dagger\mathcal N(\rho)-\rho=\tau^{-1}\big(\mathcal N^\dagger\mathcal N(\rho)-\tau\rho\big)$; `traceNorm_smul` tira $\tau^{-1}$; TN4 (§6.16) dá $\lVert\cdot\rVert_1\le\sqrt{\lvert L\rvert}\lVert\cdot\rVert_F$; DR5 (`dual_recovery_approx'`, §6.14) limita a norma HS.

**Leitura.** É a **primeira garantia de recuperação em norma de traço** do projeto, com o fator $\sqrt{\lvert L\rvert}$ da conversão explícito. Para estados puros $\lVert\rho\rVert_F=1$.

**O que NÃO é (leia antes de citar).** (i) Não é a cota $O(\sqrt\varepsilon)$ de Uhlmann/KSW: aqui $\varepsilon$ é a cegueira **em HS** e a constante é $\sim\lvert L\rvert^{5/2}/\tau$ (a conversão em traço do **complemento** — onde mora $\sqrt{\lvert E\rvert}$ — não foi feita: o erro do dual não passa por $\lVert\cdot\rVert_1$ do complemento); (ii) o recuperador $\tau^{-1}\mathcal N^\dagger$ é CP mas **não** TP em geral (DR7), então **não** é um canal; (iii) a cota é frouxa por $8$–$29\times$ nos dados (§7.17); (iv) vale com $\varepsilon$ medido em HS, e a §7.16 mostra que $\varepsilon_{\rm HS}$ pequeno **não** garante cegueira em traço do complemento — a cota acima é correta, mas só útil quando $\varepsilon_{\rm HS}\ll\sqrt\tau\,\lvert L\rvert^{-5/4}$. *De onde vem:* com $\lVert\omega\rVert_F=\sqrt\tau$ e $\lVert\rho\rVert_F=1$ a cota é $2\sqrt{\lvert L\rvert}\,\varepsilon/\sqrt\tau+\lvert L\rvert^{5/2}\varepsilon^2/\tau$; o segundo termo pede a condição acima e o primeiro pede $\varepsilon\ll\sqrt\tau\,\lvert L\rvert^{-1/2}$, que é mais fraca. Como $\tau$ pode valer $1/\lvert E\rvert$ ($\omega$ plano), a dependência em $\lvert E\rvert$ volta por $\tau$: DR5 só é independente de $\lvert E\rvert$ **antes** de dividir por $\tau$.

### 6.18 Recuperação aproximada por canal CPTP em traço — `Horizon/Quantum/ApproxRecoveryCPTP.lean`

**Construção (`exists_cptp_completion`).** Seja $Q=\mathcal N(\mathbb 1_L)=\sum_aK_aK_a^\dagger$ e $c\ge0$ com $\Delta=\mathbb 1-cQ\succeq0$. Como $\Delta=B^\dagger B$ (teorema espectral), a família de Kraus $M_a=\sqrt c\,K_a^\dagger$ ($a\in E$) e $M'_k=\lvert u\rangle\!\langle B_k\rvert$ ($k\in R$, $B_k$ = $k$-ésima linha de $B$, $u$ unitário) satisfaz $\sum M^\dagger M=cQ+B^\dagger B=\mathbb 1$ (**TP**) e
$$\mathcal R(Y)=c\,\mathcal N^\dagger(Y)+\operatorname{Tr}(\Delta Y)\,\lvert u\rangle\!\langle u\rvert .$$
É o dual escalado, **completado** com um ramo "falha" que repõe o traço e prepara o estado fixo $u$.

**Enunciado (`approx_recovery_cptp_trace`).** Se `ApproxKL V ω ε`, $V^\dagger V=\mathbb 1$, $c\ge0$ e $\mathbb 1-cQ\succeq0$, existe $\mathcal R$ **CPTP** com
$$\lVert\mathcal R(\mathcal N(\rho))-\rho\rVert_1\le(1+\sqrt{\lvert L\rvert})\sqrt{\lvert L\rvert}\Big(c\,(2\varepsilon\lVert\omega\rVert_F+\lvert L\rvert^2\varepsilon^2)+\lvert c\tau-1\rvert\Big)\lVert\rho\rVert_F,\quad\tau=\lVert\omega\rVert_F^2.$$

**Prova.** (1) $\mathcal R(\mathcal N(\rho))-\rho=X+t\,\lvert u\rangle\!\langle u\rvert$ com $X=c\mathcal N^\dagger\mathcal N(\rho)-\rho$, $t=\operatorname{Tr}(\Delta\mathcal N(\rho))$. (2) $\mathcal R\circ\mathcal N$ preserva traço ($V^\dagger V=\mathbb 1$ e $\sum M^\dagger M=\mathbb 1$) ⇒ $t=-\operatorname{Tr}X$, logo $\lvert t\rvert\le\lVert X\rVert_1$ (TN1 com $W=\mathbb 1$). (3) $\lVert\lvert u\rangle\!\langle u\rvert\rVert_1\le\sqrt{\lvert L\rvert}$ (TN4). (4) $\lVert\mathcal R\mathcal N\rho-\rho\rVert_1\le(1+\sqrt{\lvert L\rvert})\lVert X\rVert_1$. (5) $X=c(\mathcal N^\dagger\mathcal N\rho-\tau\rho)+(c\tau-1)\rho$; triangular + TN4 + DR5 (§6.14).

**O que é, e o que NÃO é.**
* É a **primeira garantia de recuperação aproximada por canal CPTP em norma de traço** do projeto — mas **condicional** em $\mathbb 1-cQ\succeq0$, hipótese **não** derivada de $\varepsilon$-cegueira.
* Para $c=\tau^{-1}$ (o dual "natural", termo $\lvert c\tau-1\rvert=0$) a hipótese é $\mathcal N(\mathbb 1_L)\le\tau\mathbb 1_R$ e **falha em Haar** (§7.18: $\lambda_{\max}(Q)/\tau\approx1{,}07$–$2{,}2$, decaindo lentamente a 1 com $\lvert R\rvert$). Com $c=1/\lambda_{\max}(Q)$ a hipótese vale sempre, mas $\lvert c\tau-1\rvert=1-\tau/\lambda_{\max}$ ($\approx0{,}06$–$0{,}13$ em $\lvert R\rvert=1024$) domina a cota.
* **Não** é $O(\sqrt\varepsilon)$ de Uhlmann/KSW; a constante é $(1+\sqrt{\lvert L\rvert})\sqrt{\lvert L\rvert}\approx\lvert L\rvert$ vezes a de DR5, mais um termo $\lvert c\tau-1\rvert$ que **não vai a zero nem com $\varepsilon\to0$**: a cota só é informativa para $\lvert R\rvert$ muito grande (§7.18).
* **Defeito estrutural (apontado na revisão):** a construção **não recupera nem códigos exatos** ($\varepsilon=0$), a menos que $\omega$ tenha espectro plano. No caso exato $V=U(\mathbb 1_L\otimes\lvert\psi\rangle)$, $Q=U(\mathbb 1_L\otimes\sigma)U^\dagger$ com $\operatorname{spec}\sigma=\operatorname{spec}\omega$, logo $\lambda_{\max}(Q)=\max_ip_i\ge\sum p_i^2=\tau$, com igualdade só se $\omega$ é plano no suporte. Então $c=\tau^{-1}$ é inadmissível e, com $c=1/\lambda_{\max}$, $\mathcal R\mathcal N(\rho)=c\tau\rho+(1-c\tau)\lvert u\rangle\!\langle u\rvert\ne\rho$ (exemplo conferido: $\psi=\sqrt{0{,}9}\lvert00\rangle+\sqrt{0{,}1}\lvert11\rangle$ dá $c\tau=0{,}911$ e erro em traço $0{,}17$ com $\varepsilon=0$). Ou seja, a falha de $c=\tau^{-1}$ em Haar **não** é só efeito de aproximação: a hipótese equivale, no caso exato, a $\omega$ plano ($[[5,1,3]]$ satisfaz por ter $\omega$ plano; Haar tende a isso quando $\omega\to\mathbb 1/\lvert E\rvert$). **Moral:** este completamento é um resultado fraco; o recuperador CPTP *exato* para $\omega$ geral continua sendo o de Petz (§6.8).
* O erro real é **muito** maior que o do mapa de Petz (recuperação exata nos códigos cegos; TP só no suporte de $\mathcal N(\sigma)$, §6.8): o ramo "falha" gasta probabilidade.

### 6.19 Fidelidade de emaranhamento: produto, desfasamento e apagamento — `Horizon/Quantum/EntanglementFidelity.lean`

`THEOREM` (aritmética dos canais-modelo). **Definição.** Para um canal de Kraus $\{M_i\}$ em $\mathbb C^l$, com entrada maximamente emaranhada,
$$F_e=\frac{\sum_i\lvert\operatorname{Tr}M_i\rvert^2}{l^2}\qquad(\texttt{entFid}).$$

| # | Enunciado (nome em Lean) | Prova (ideia) |
|---|---|---|
| EF1 | $F_e(\Phi\otimes\Psi)=F_e(\Phi)\,F_e(\Psi)$ (`entFid_kron`, Kraus $A_i\otimes B_j$) | $\operatorname{Tr}(A\otimes B)=\operatorname{Tr}A\operatorname{Tr}B$ (`Matrix.trace_kronecker`); a soma sobre pares fatora; $\operatorname{card}(l\times l')=l\,l'$ |
| EF2 | $F_e\le1$ se $\sum M_i^\dagger M_i=\mathbb 1$ (`entFid_le_one`) | Cauchy–Schwarz em HS: $\lvert\operatorname{Tr}M\rvert^2\le l\operatorname{Tr}(M^\dagger M)$ (usa `norm_trace_conjTranspose_mul_le` com $\mathbb 1$); somar e usar $\sum\operatorname{Tr}M^\dagger M=\operatorname{Tr}\mathbb 1=l$ |
| EF3 | desfasamento em $m$ setores ($\sum P_i=\mathbb 1$): $F_e\ge1/m$ (`one_div_card_le_entFid`) | $l=\lvert\sum\operatorname{Tr}P_i\rvert\le\sum\lvert\operatorname{Tr}P_i\rvert$ e $(\sum x_i)^2\le m\sum x_i^2$ (`sq_sum_le_card_mul_sum_sq`) |
| EF4 | com traços iguais (mesmo posto): $F_e=1/m$ (`entFid_dephase`) | $m\operatorname{Tr}P_{i_0}=l$ $\Rightarrow$ $\lvert\operatorname{Tr}P_i\rvert=l/m$; $\sum_i(l/m)^2/l^2=1/m$ |
| EF5 | apagar e repor um estado puro $u$ (Kraus $\lvert u\rangle\!\langle i\rvert$): $F_e=1/l^2$ (`entFid_erase`) | $\operatorname{Tr}(\lvert u\rangle\!\langle i\rvert)=u_i$ e $\sum_i\lvert u_i\rvert^2=1$ |
| EF6 | desfasamento ($m$ setores em $l$) $\otimes$ apagamento (em $l'$): $F_e=\dfrac1{m\,l'^2}$ (`entFid_dephase_kron_erase`) | EF1 + EF4 + EF5 |

`#print axioms` de todos: `propext`, `Classical.choice`, `Quot.sound` (os três padrão).

**Leitura física (condicional).** EF6 é a *aritmética* de $1-F_e=1-1/\lvert S\rvert$ (§7.26): **se** o canal efetivo for desfasamento $\otimes$ apagamento (conjectura da §7.26) e o subgrupo $S$ de Paulis lógicos que vazam tiver centro de tamanho $m=2^c$ e $j$ qubits inteiros, então $\lvert S\rvert=m\cdot4^j$ e $F_e=1/(m\,l'^2)$ com $l'^2=4^j$: cada gerador do centro multiplicaria $F_e$ por $\tfrac12$, cada qubit lógico perdido por $\tfrac14$ (fatores **multiplicativos** em $F_e$, via EF1). A decomposição $\lvert S\rvert=2^c4^j$ (centro mais parte simplética) é fato padrão de álgebra linear em $\mathbb F_2$, **não formalizado**.

**Notas sobre os enunciados.** EF3/EF4 só usam $\sum P_i=\mathbb 1$ (e traços iguais): não exigem que os $P_i$ sejam projetores; EF5 cobre só reposição de estado **puro** (para $\sigma$ misto fixo o valor é o mesmo, $\operatorname{Tr}\sigma/l^2$, mas não está formalizado); em EF6, o desfasamento da §7.26 atua no fator de dimensão complementar, não em $l$ total (o valor final é o mesmo).

**O que NÃO está provado (importante).**
* **Que o canal efetivo $\mathcal R_{\rm Petz}\circ\mathcal N$ de um código estabilizador seja** desfasamento $\otimes$ apagamento (decomposição centro/simplética de $S$). **Nota posterior:** a derivação de $1-1/\lvert S\rvert$ passou a usar o PTM do canal (H17, §7.28) e a dualidade simplética (§6.20), sem essa decomposição; EF1–EF6 permanecem como a aritmética dos canais-modelo. EF1–EF6 só dizem quanto vale $F_e$ **se** o canal é esse; o valor $1/\lvert S\rvert$ para o Petz está provado por outro caminho (§6.27).
* **Que o Petz atinge esse $F_e$** (ou que é ótimo): não está nesta seção; ver §6.27 (atinge) e §6.30 (ótimo).
* EF4 exige **traços iguais**; setores de postos diferentes dão $F_e>1/m$ (EF3 só dá a desigualdade).
* $F_e$ de entrada maximamente emaranhada **não distingue** $S$ abeliano de não abeliano de mesmo tamanho (EF6 depende de $m\,l'^2$ apenas).

### 6.20 Dualidade simplética sobre $\mathbb F_2$: $\lvert S\rvert\cdot\lvert S^\perp\rvert=4^k$ — `Horizon/Codes/SymplecticDuality.lean`

`THEOREM`. **Objetos.** Paulis em $k$ qubits, módulo fase, são vetores $(x,z)\in\mathbb F_2^k\times\mathbb F_2^k$ (`PauliVec k`); a **forma simplética** $\langle a,b\rangle=x_a\!\cdot\! z_b+z_a\!\cdot\! x_b$ (`sympForm k`, uma `BilinForm (ZMod 2)`) é $0$ exatamente quando os Paulis comutam. Para um subgrupo (subespaço) $S$, $S^\perp$ = comutante de $S$ no grupo de Pauli (`LinearMap.BilinForm.orthogonal`).

| # | Enunciado | Prova |
|---|---|---|
| SD1 | `sympForm_nondegenerate`: $\langle a,\cdot\rangle\equiv0\Rightarrow a=0$ | testar com os vetores canônicos $(0,e_i)$ e $(e_i,0)$; a forma é simétrica |
| SD2 | `card_mul_card_orthogonal`: $\lvert S\rvert\cdot\lvert S^\perp\rvert=4^k$ | `finrank_orthogonal` (Mathlib, forma não degenerada): $\dim S^\perp=2k-\dim S$; $\lvert V\rvert=2^{\dim V}$ (`Module.natCard_eq_pow_finrank`) |
| SD3 | `card_orthogonal_div`: $\lvert S^\perp\rvert/4^k=1/\lvert S\rvert$ em $\mathbb R$ | SD2 |

`#print axioms`: `propext`, `Classical.choice`, `Quot.sound`.

**O que NÃO é.** Só a identidade de contagem: não diz nada sobre canais. A ponte para $F_e=1/\lvert S\rvert$ usa ainda (i) H17 (PTM de $\mathrm{Petz}\circ\mathcal N$), (ii) a identidade $F_e=\frac1{4^k}\sum\Lambda_{aa}$ e (iii) a identificação "subgrupo de Paulis = subespaço, comutante = `orthogonal`". **As três estão em Lean** noutras seções: (i) §6.27–6.29, (ii) §6.22, (iii) `Ssub`, §6.26.

---

### 6.21 $F_e$ a partir de uma base de operadores com propriedade de twirl — `Horizon/Quantum/EntanglementPTM.lean`

`THEOREM` (Lean, sem `sorry`; axiomas `propext, Classical.choice, Quot.sound`). Formaliza a **identidade abstrata** por trás de $F_e=\frac1{4^k}\sum_a\Lambda_{aa}$ (§7.28).

**Hipótese (twirl).** $B:\kappa\to M_l(\mathbb C)$ e $c\in\mathbb C$ com $\displaystyle\sum_a B_a^\dagger XB_a=c\,\operatorname{Tr}(X)\,\mathbb 1$ para toda $X$.

**Expressões.** Para $\Lambda(X)=\sum_iM_iXM_i^\dagger$ (Lean: `sum_trace_conj_chan`, `entFid_eq_sum_trace_basis`):
$$\sum_a\operatorname{Tr}\!\bigl(B_a^\dagger\Lambda(B_a)\bigr)=c\sum_i\operatorname{Tr}(M_i)\overline{\operatorname{Tr}(M_i)},\qquad c\,l^2\,F_e=\sum_a\operatorname{Tr}\!\bigl(B_a^\dagger\Lambda(B_a)\bigr),\quad F_e=\frac{\sum_i\lvert\operatorname{Tr}M_i\rvert^2}{l^2}.$$
**Legenda.** $l$ = dimensão; $M_i$ = Kraus de $\Lambda$; $B_a$ = base; $c$ = constante do twirl.

**Prova (passo a passo).** (1) Troque as somas em $a$ e $i$. (2) $\operatorname{Tr}(B_a^\dagger M_iB_aM_i^\dagger)=\operatorname{Tr}\bigl((B_a^\dagger M_iB_a)M_i^\dagger\bigr)$ (associatividade). (3) Some em $a$ usando a hipótese com $X=M_i$: obtém-se $c\operatorname{Tr}(M_i)\operatorname{Tr}(M_i^\dagger)$. (4) $\operatorname{Tr}(M_i^\dagger)=\overline{\operatorname{Tr}M_i}$ e $z\bar z=\lvert z\rvert^2$.

**Instância provada (`matrixUnit_twirl`, `entFid_eq_sum_matrixUnits`).** Unidades matriciais $E_{pq}$ satisfazem a hipótese com $c=1$ (não vacuidade), e então $l^2F_e=\sum_{p,q}\operatorname{Tr}(E_{pq}^\dagger\Lambda(E_{pq}))$.

**Leitura física.** $F_e$ é a média dos "autovalores de Pauli" porque os Paulis formam uma base de erro ortogonal com twirl $c=l$: então $\sum_a\operatorname{Tr}(P_a^\dagger\Lambda P_a)=l^3F_e$, isto é $F_e=\frac1{l^2}\sum_a\Lambda_{aa}$ com $\Lambda_{aa}=\operatorname{Tr}(P_a^\dagger\Lambda(P_a))/l$ e $l^2=4^k$.

**O que NÃO está provado.** (a) ~~Paulis~~ resolvido na §6.22: a base de Pauli satisfaz a hipótese com $c=2^k$. (b) Nada sobre Petz nem sobre H17. (c) Não há hipótese de CPTP (não precisa).

### 6.22 A base de Pauli tem twirl com $c=2^k$, logo $F_e=\frac1{4^k}\sum_p\Lambda_{pp}$ — `Horizon/Quantum/PauliBasis.lean`

`THEOREM` (Lean, sem `sorry`; axiomas `propext, Classical.choice, Quot.sound`). Fecha a lacuna (a) da §6.21.

**Definições.** Índices $j\in\mathbb F_2^k$ (Lean: `Fin k → ZMod 2`); $\chi_z(j)=\prod_t(-1)^{z_tj_t}$; para $p=(x,z)$, $P_p=X^xZ^z$ com $(P_p)_{ij}=[\,i=j+x\,]\,\chi_z(j)$.

**Expressões.**
$$\sum_{p}P_p^\dagger XP_p=2^k\operatorname{Tr}(X)\,\mathbb 1\quad(\texttt{pauli\_twirl}),\qquad F_e=\frac1{4^k}\sum_{p}\Lambda_{pp},\ \ \Lambda_{pp}=\frac{\operatorname{Tr}(P_p^\dagger\Lambda(P_p))}{2^k}\quad(\texttt{entFid\_eq\_sum\_pauli}).$$
**Legenda.** $p$ percorre $\mathbb F_2^k\times\mathbb F_2^k$ ($4^k$ Paulis); $\Lambda(X)=\sum_iM_iXM_i^\dagger$ qualquer canal de Kraus em $k$ qubits.

**Prova (passo a passo).** (1) $(P_p^\dagger XP_p)_{ab}=\chi_z(a)\,X_{a+x,\,b+x}\,\chi_z(b)$, pois $\chi$ é real e $P_p$ tem uma entrada por coluna. (2) $\chi_z(a)\chi_z(b)=\chi_z(a+b)$ (fator a fator em $\mathbb F_2$). (3) **Ortogonalidade de caracteres:** $\sum_z\chi_z(d)=\prod_t\sum_{s\in\mathbb F_2}(-1)^{sd_t}=2^k[d=0]$. (4) Somando em $z$: só sobrevive $a=b$ (em $\mathbb F_2$, $a+b=0\iff a=b$), com fator $2^k$. (5) Somando em $x$: $\sum_xX_{a+x,a+x}=\operatorname{Tr}X$ (reindexação). Logo a matriz é $2^k\operatorname{Tr}(X)\,\mathbb 1$. A fórmula de $F_e$ sai de `entFid_eq_sum_trace_basis` (§6.21) com $c=2^k$ e $l=2^k$: $2^k(2^k)^2F_e=\sum_p\operatorname{Tr}(P_p^\dagger\Lambda P_p)$.

**Ponte condicional (Lean: `entFid_eq_inv_card_of_ptm`).** Se $\Lambda_{pp}=\mathbf 1[p\in S^\perp]$ para um subespaço $S\le\mathbb F_2^{2k}$, então $F_e=\lvert S^\perp\rvert/4^k=1/\lvert S\rvert$ (combina `entFid_eq_sum_pauli` com SD3, §6.20). É a cadeia da §7.28 inteira **menos H17**.

**Leitura física.** $F_e$ é a média dos $4^k$ "autovalores de Pauli" $\Lambda_{pp}$ do canal: a identidade que ligava o PTM de Petz∘$\mathcal N$ a $F_e=1/\lvert S\rvert$ na §7.28/§7.50 deixa de ser "padrão não formalizada".

**O que NÃO está provado.** (a) Nada sobre Petz, $S$ ou H17: só a identidade algébrica de $F_e$ por Paulis. (b) Não há hipótese de CPTP nem de que $\Lambda$ seja um código. (c) ~~A prova de H17 continua no papel~~ **atualização (§6.27):** H17 está em Lean para toda `StabIso` e para a família HP–Clifford (§6.28–6.31). (d) A hipótese de `entFid_eq_inv_card_of_ptm` ($\Lambda_{pp}=\mathbf 1[p\in S^\perp]$) é exatamente H17: provada em Lean para `StabIso` (§6.27) e para HP–Clifford (§6.28); que ela seja satisfazível (ex.: canal identidade com $S=\{0\}$) não foi verificado em Lean.

### 6.23 Petz fixa $P$ se o ambiente "não vê" $P$ — `Horizon/Recovery/PetzIntertwine.lean`

`THEOREM` (Lean, sem `sorry`; axiomas `propext, Classical.choice, Quot.sound`). Passo algébrico final da prova de H17 (§7.50), sem Clifford nem estabilizadores.

**Enunciado.** $\mathcal N(X)=\sum_aK_aXK_a^\dagger$ com $\sum K_a^\dagger K_a=\mathbb 1$; $\sigma=c^2\mathbb 1$ ($c\ne0$); $S$ a pseudo-inversa de $\sqrt{\mathcal N(\sigma)}$; $P$, $h$ **unitários** com $K_aP=hK_a$ ($\forall a$). Então
$$\mathcal R_{\rm Petz}(\mathcal N(P))=P\qquad(\texttt{petz\_recovers\_of\_unitary\_intertwine}).$$
**Legenda.** $K_a=(\mathbb 1\otimes\langle a|)V$; $K_aP=hK_a\iff VP=(h\otimes\mathbb 1)V$.

**Prova (passo a passo).** (1) $\mathcal N(P)=h\,N_1$, $N_1=\sum K_aK_a^\dagger=\mathcal N(\mathbb 1)$. (2) $hN_1h^\dagger=N_1$ (pois $PP^\dagger=\mathbb 1$ e $K_aP=hK_a$), logo $h$ comuta com $\tau=c^2N_1$. (3) $h$ comuta com $S$: para cada autovetor $x$ de $\tau$, $hx$ é autovetor de mesmo autovalor, e $S$ age como $g(\mu)$ em ambos (`IsPinvSqrt.commute`). (4) Suporte: $(S\tau S)K_a=K_a$ (mesmo argumento de `petz_fixes`). (5) $S\,hN_1\,S=\frac1{c^2}h\,\Pi$, $\Pi=S\tau S$; então $\mathcal N^\dagger(\cdot)$ dá $\frac1{c^2}\sum K_a^\dagger hK_a=\frac1{c^2}\sum K_a^\dagger K_aP=\frac1{c^2}P$, e $\mathcal R(Y)=s\,\mathcal N^\dagger(SYS)\,s$ com $s=c\mathbb 1$ devolve $P$.

**Leitura física.** Se uma operação $h$ só na radiação coletada $R$ reproduz o efeito de $P$ no código (o ambiente $E$ não "vê" $P$), o mapa de Petz com referência maximamente misturada recupera $P$ exatamente.

**O que NÃO está provado.** (a) Que num código estabilizador existe tal $h$ para todo $P\in S^\perp$ (L1): **não está neste arquivo**, mas está em Lean na §6.26 (`exists_intertwine`). (b) Que $\mathcal R\circ\mathcal N$ anula $P\notin S^\perp$: idem, §6.27 (T2, `chan_pauli_eq_zero`). (c) Só $\sigma\propto\mathbb 1$.

### 6.24 Álgebra de Paulis: produto, comutação, traço e completude — `Horizon/Quantum/PauliAlgebra.lean`

`THEOREM` (Lean, sem `sorry`; axiomas padrão). Com $P_p=X^xZ^z$, $p=(x,z)\in\mathbb F_2^k\times\mathbb F_2^k$ (§6.22):
$$P_pP_q=(-1)^{z\cdot x'}P_{p+q},\quad P_p^\dagger P_p=\mathbb 1,\quad P_pP_q=(-1)^{\omega(p,q)}P_qP_p,\quad \operatorname{Tr}P_p=2^k[p=0],\quad \sum_p\operatorname{Tr}(P_p^\dagger Y)\,P_p=2^k\,Y,$$
com $q=(x',z')$ e $\omega(p,q)=x\cdot z'+z\cdot x'$ (`sympForm`, §6.20). Lean: `pauli_mul`, `pauli_unitary_left/right`, `pauli_comm`, `trace_pauli`, `pauli_complete`.

**Prova (resumo).** Entradas: $(P_p)_{ij}=[i=j+x]\chi_z(j)$. Produto: $\chi_z(j+x')=\chi_z(j)\chi_z(x')$ e $\chi_z\chi_{z'}=\chi_{z+z'}$. Comutação: compare $P_pP_q$ e $P_qP_p$ ($\chi_z(x')\chi_{z'}(x)^{-1}=(-1)^\omega$). Traço: $\sum_j\chi_z(j)=2^k[z=0]$. Completude: $\sum_p\overline{(P_p)_{ba}}(P_p)_{ij}=2^k[a=j][b=i]$ (ortogonalidade de caracteres, §6.22).

**Leitura física.** É a álgebra de Pauli: dois Paulis comutam ou anticomutam conforme a forma simplética, e os $4^k$ Paulis formam uma base ortogonal de matrizes — o que permite "ler" um operador pelos seus coeficientes de Pauli.

**O que NÃO está provado.** Nada sobre códigos, canais ou Petz: é só álgebra de Pauli em $k$ qubits.

### 6.25 Paulis físicos em $R\otimes E$ e expansão de operadores que (anti)comutam com Paulis — `Horizon/Quantum/PhysPauli.lean`, `Horizon/Quantum/PauliExpand.lean`

`THEOREM` (Lean, sem `sorry`; axiomas padrão). Em $R\otimes E$ ($r$ e $e$ qubits) o Pauli físico é $Q_g=P_{g_R}\otimes P_{g_E}$, $g=(g_R,g_E)$, com forma simplética $\omega=\omega_R+\omega_E$ (`physForm`). Lean: `Qm_mul` ($Q_gQ_{g'}=\kappa\,Q_{g+g'}$, $\kappa=\chi_{g_R.z}(g'_R.x)\chi_{g_E.z}(g'_E.x)$), `Qm_unitary_left/right`, `Qm_comm` ($Q_gQ_{g'}=(-1)^{\omega(g,g')}Q_{g'}Q_g$), `Qm_zero`, `Qm_E` ($Q_{(0,q)}=\mathbb 1\otimes P_q$). Em $k$ qubits: `pauli_adj` ($P_p^\dagger=(-1)^{z\cdot x}P_p$), `trace_adj_pauli_mul` ($\operatorname{Tr}(P_a^\dagger P_b)=2^k[a=b]$) e

$$(\texttt{pauli\_eigen\_char})\quad X\ne0,\ \ XP_c=(-1)^{\chi(c)}P_cX\ \ \forall c\ \Longrightarrow\ \exists b,\mu:\ X=\mu P_b\ \wedge\ \chi(c)=\omega(b,c)\ \forall c.$$

**Prova (resumo).** Expanda $X=\sum_a x_aP_a$ (completude, §6.24). A hipótese dá $x_a\,[(-1)^{\chi(c)}-(-1)^{\omega(a,c)}]=0$ para todo $c$; como $X\ne0$ há $b$ com $x_b\ne0$, logo $\chi=\omega(b,\cdot)$; e $x_a\ne0\Rightarrow\omega(a,\cdot)=\omega(b,\cdot)\Rightarrow a=b$ (não degenerescência de $\omega$).

**Leitura física.** Um operador que comuta ou anticomuta com todo Pauli, com sinais dados por um caractere, é (a menos de um escalar) um único Pauli: é o que permite concluir que uma unitária "lógica" é um Pauli.

**O que NÃO está provado.** Nada sobre códigos: álgebra de Paulis em $k$ e $r+e$ qubits.

### 6.26 Isometrias estabilizadoras `StabIso`, a Afirmação 1 e o Lema L1 — `Horizon/Codes/StabilizerCode.lean`

`THEOREM` (Lean, sem `sorry`; axiomas padrão), **condicional à estrutura `StabIso`**. `StabIso k r e` é uma isometria $V:\mathbb C^{2^k}\to\mathbb C^{2^r}\otimes\mathbb C^{2^e}$ ($R\otimes E$) com: (i) $V^\dagger V=\mathbb 1$; (ii) **covariância**: $VP_a=c_a\,Q_{\varphi(a)}V$ para todo Pauli lógico; (iii) um conjunto finito $G_s$ de Paulis físicos com $Q_gV\propto V$ e (iv) $VV^\dagger=\sum_{g\in G_s}\mathrm{coef}_g\,Q_g$. Definimos os subespaços $\mathbb F_2$ $G'=\{g:\ Q_gV\propto V\}$ e $S=\{b:\ VP_b=\mu\,Q_{(0,q)}V\}$ (`Gp`, `Ssub`; `Submodule`, fechados por soma por `Qm_mul`). Resultados:

* **Afirmação 1** (`claim1`): $a\in S^\perp$ e $q\perp G'_E$ implicam $\omega_E(q,\varphi(a)_E)=0$ (usa `pauli_eigen_char` e a expansão (iv));
* **L1** (`exists_intertwine`): $a\in S^\perp\Rightarrow\exists h$ **unitário** em $R$ com $K_cP_a=hK_c$ para todo $c$, $K_c=$ `kraus V c`.

**Prova (resumo; é a da §7.50 sem contagem de $|G^\perp|$).** Com $A=\{g_E:g\in G'\}$, `claim1` dá $\varphi(a)_E\in A^{\perp\perp}=A$ (`LinearMap.BilinForm.orthogonal_orthogonal`, $\omega_E$ não degenerada). Logo existe $g_0\in G'$ com $(g_0)_E=\varphi(a)_E$; então $Q_{\varphi(a)+g_0}$ age só em $R$, $VP_a=n\,(A_R\otimes\mathbb 1)V$ e $n=$ fase unitária (de $V^\dagger V=\mathbb 1$). `kraus_mul_of_kron` converte em $K_cP_a=(nA_R)K_c$.

**Leitura física.** Um Pauli lógico invisível ao ambiente (ortogonal ao grupo $S$ que "vaza") é implementado por uma unitária só em $R$, que atravessa todos os Kraus — a condição de Knill–Laflamme "estabilizadora".

**O que NÃO está provado.** (a) ~~Que os códigos HP–Clifford satisfazem `StabIso`~~ **resolvido na §6.28**; histórico: (ii)–(iv) são hipóteses da estrutura, não deduzidas de $V|m\rangle=(W\otimes\mathbb 1)(|m\rangle\otimes|\Phi\rangle)$. Falta formalizar $W$ Clifford, $|\Phi\rangle$ e a reindexação $(D,Z,R_e)\to(R,E)$. (b) ~~`StabIso` não vazia~~ exibida: `hpBase` (§6.28). (c) Não há lema sobre o tamanho de $G'$ ou $S$.

### 6.27 H17 formalizada: $F_e(\mathcal R_{\rm Petz}\circ\mathcal N)=1/|S|$ para `StabIso` — `Horizon/Codes/StabilizerFidelity.lean`

`THEOREM` (Lean, sem `sorry`; axiomas `propext, Classical.choice, Quot.sound`), **condicional a `StabIso`**. Para $C:$ `StabIso k r e`, $K_c=$ `kraus C.V c`, $s=\mathbb 1$ (o mapa de Petz com $\sigma\propto\mathbb 1$ não depende da escala de $\sigma$) e $S$ pseudo-inversa da raiz de $\tau=\mathcal N(\mathbb 1)$:
$$\mathcal R(\mathcal N(P_a))=\begin{cases}P_a& a\in S^\perp\\0&a\notin S^\perp\end{cases}\qquad\text{e}\qquad F_e\big(\{M_aK_c\}\big)=\frac1{|S|}\quad(S=\texttt{C.Ssub}).$$
Lean: `petz_krausMap_pauli_of_mem` (L1 + `petz_recovers_of_unitary_intertwine`, §6.23), `chan_pauli_eq_zero` (**T2**), `petz_krausMap_pauli_of_not_mem`, `entFid_petz_stabIso` (via `entFid_eq_inv_card_of_ptm`, §6.22).

**Prova de T2 (`chan_pauli_eq_zero`).** Se $VP_b=\mu(\mathbb 1\otimes B)V$ e $\omega(b,a)=1$: $P_bP_aP_b^\dagger=-P_a$; então $\mathcal N(-P_a)=\mathcal N(P_bP_aP_b^\dagger)=\lvert\mu\rvert^2\operatorname{Tr}_E[(\mathbb 1\otimes B)VP_aV^\dagger(\mathbb 1\otimes B)^\dagger]=\mathcal N(P_a)$ (`traceE_conj_kron`: $\operatorname{Tr}_E$ é invariante por conjugação unitária em $E$, via $\operatorname{Tr}(Y\operatorname{Tr}_EZ)=\operatorname{Tr}((Y\otimes\mathbb 1)Z)$; $\lvert\mu\rvert=1$ de $V^\dagger V=\mathbb 1$). Logo $2\mathcal N(P_a)=0$.

**Leitura física.** Para um código estabilizador, a recuperação de Petz deixa intactos os Paulis lógicos que o ambiente não mede e apaga os que ele mede: o canal efetivo é o twirl sobre $S$, e $F_e=1/|S|$ — a conjectura H17 (§7.28), agora com prova em Lean.

**O que NÃO foi provado.** (a) ~~`StabIso` para HP–Clifford~~ **resolvido na §6.28** (módulo a identificação de $U$ com $W\otimes\mathbb 1$ mais reindexação, explicitada lá). (b) Só $\sigma\propto\mathbb 1$ (entrada maximamente misturada). (c) Nada sobre recuperação ótima (a cota $F_e^{\rm ótimo}\le1/|S|$ é numérica, §7.49). (d) ~~`StabIso` não vazia~~ exibida em `hpBase` (§6.28).

### 6.28 H17 para Hayden–Preskill–Clifford: fechamento de `StabIso` por Cliffords e o código base de Bell — `Horizon/Codes/HPClifford.lean`, `Horizon/Codes/HPBase.lean`

`THEOREM` (Lean, sem `sorry`; axiomas `propext, Classical.choice, Quot.sound`). Fecha a lacuna (a) das §6.26–6.27.

* **Fechamento** (`StabIso.mapClifford`). Se `C` é `StabIso` e `U` é unitária ($U^\dagger U=\mathbb 1=UU^\dagger$) com $UQ_{g_0}=c\,Q_gU$ para todo $g_0$ (leva Paulis em Paulis, a menos de escalar), então $UV$ é `StabIso` (de outro corte $R\times E$). *Prova.* Isometria: $V^\dagger U^\dagger UV=\mathbb 1$. Covariância: $UVP_a=cU Q_\varphi V=cc_2Q_gUV$. Estabilizadores: $Q_gUV=c^{-1}UQ_{g_0}V\propto UV$ ($c\ne0$ porque $U$ é injetiva e $Q_{g_0}$ unitário). Projetor: $UVV^\dagger U^\dagger=\sum_{g_0}\mathrm{coef}\,c\,Q_{f(g_0)}$, agrupando por fibras de $f$.
* **Base de Bell** (`hpBase`). $V_0|m\rangle=|\Phi\rangle_{R\,B}\otimes|m\rangle$, com $R=n_B$ qubits e $E=(B,m)$, $n_B+k$ qubits (concatenação `Fin.append`, `pauli_append`: $P_{u\oplus v}=P_u\otimes P_v$). Provado: $V_0^\dagger V_0=\mathbb 1$; covariância $V_0P_a=Q_{(0,\,0\oplus a)}V_0$; estabilizadores $Q_{(p,\,p\oplus0)}V_0=V_0$ (sinal exatamente $+1$, convenção $X^xZ^z$ real); projetor de Bell $V_0V_0^\dagger=4^{-n_B}\sum_pQ_{(p,\,p\oplus0)}$ (`bell_sum`: $\sum_pP_p(a,b)P_p(c,d)=2^{n}[a=c][b=d]$).
* **Teorema** (`entFid_hp_clifford`). Para toda $U$ unitária que leva Paulis em Paulis, $V=U\,V_0$ satisfaz $F_e(\{M_aK_c\})=1/|S|$, $S=\{b:\ VP_b=\mu\,Q_{(0,q)}V\}$ (`Nat.card`). `entFid_hp_base`: caso $U=\mathbb 1$ (hipóteses satisfazíveis).

**Leitura física.** $V|m\rangle=(W\otimes\mathbb 1_{R_e})(|m\rangle\otimes|\Phi\rangle_{BR_e})$ com $W$ Clifford é $U V_0$ com $U=(W\otimes\mathbb 1)\circ$(reindexação de qubits $(m,B,R_e)\to(D,R_e,Z)$), que leva Paulis em Paulis. Logo a conjectura H17 vale, com prova em Lean, para toda a família HP–Clifford **desde que se aceite essa identificação de $U$**.

**O que NÃO está provado.** (a) ~~Não construí o $U$ concreto~~ **resolvido na §6.29** (circuitos de $H$, $S$, CNOT e a reindexação por carta). (b) Só $\sigma\propto\mathbb 1$. (c) ~~Nada sobre recuperação ótima~~ **resolvido na §6.30**. (d) Gs "finito" em `StabIso` não restringe nada (`PhysVec` é finito): o conteúdo de (iii)+(iv) é $VV^\dagger\in\operatorname{span}\{Q_g\}$.

### 6.29 Cliffords e circuitos $\{H,S,\mathrm{CNOT}\}$ como $U$ do código HP — `Horizon/Codes/HPCliffordN.lean`

`THEOREM` (Lean, sem `sorry`; axiomas `propext, Classical.choice, Quot.sound`). Fecha a lacuna (a) da §6.28.

* **Definição.** `IsCl W`: $W$ ($N$ qubits) normaliza os Paulis, $WP_p=c\,P_qW$ (com `IsCl W` sozinho, $W=0$ e $c=0$ passam; todo teorema exige também $W$ unitário, e **Clifford = `IsCl` + unitário**). `PChart r e N`: identificação $R\otimes E\simeq N$ qubits que leva $Q_g$ em $P_{\mathrm{lab}(g)}$; `appChart`: $R$ nos $r$ primeiros qubits, $E$ nos $e$ seguintes (`pauli_append`, §6.28); `chart_exists`: existe carta quando $r+e=N$. Desde a revisão do Opus, `entFid_hp_cliffordN/circuit/physical` valem para **toda** carta `cO` (`∀ cO`), não para “alguma” carta escolhida pela prova; a hipótese $r+e=N$ ficou implícita em `cO`.
* **Teorema** (`entFid_hp_cliffordN`). Para $W$ unitário com `IsCl W` em $N=n_B+(n_B+k)$ qubits e $r+e=N$, $U=W$ reindexado satisfaz as hipóteses de `entFid_hp_clifford` (`isCl_hCl`, `isCl_unitary`, por `submatrix` e `Matrix.submatrix_mul_equiv`): $F_e=1/|S|$.
* **Circuitos** (`entFid_hp_circuit`). `Gate` $=H_t\mid S_t\mid\mathrm{CNOT}_{s,t}$ ($s\ne t$), `circMat l` = produto. `circMat_clifford`: todo circuito é **unitário e Clifford**. Peças: `IsCl.mul`, `IsCl.pauli`, `permMat_isCl` (qualquer automorfismo linear $L$ de $\mathbb F_2^N$, em particular CNOT e permutações de qubits: $M_LP_{(x,z)}M_L^{-1}=P_{(Lx,\,L^{-\top}z)}$), `sGate_isCl` ($S_tP_{(x,z)}S_t^\dagger=i^{x_t}P_{(x,\,z+x_te_t)}$), `hGate_isCl` ($H_tP_{(x,z)}H_t^\dagger=(-1)^{x_tz_t}P_{(x[t\mapsto z_t],\,z[t\mapsto x_t])}$, identidade de fases `phase_id` conferida nos $2^5$ casos), `hGate_unitary`, `permMat_unitary`, `sGate_unitary`.

**Leitura física.** Qualquer circuito de $H$, $S$ e CNOT (e qualquer reordenação de qubits, que é um automorfismo linear) aplicado ao par (registro lógico, meio de Bell) produz um código cuja recuperação de Petz tem $F_e=1/|S|$: a conjectura H17 (§7.28) está provada em Lean para toda a família HP–Clifford, sem passar por papel.

**O que NÃO está provado.** (a) A conversão do **texto** "$V|m\rangle=(W\otimes\mathbb 1_{R_e})(|m\rangle\otimes|\Phi\rangle_{BR_e})$" para $V=U\,V_0$: $V_0$ põe $R_e$ como $R$ e $(B,m)$ como $E_0$ (§6.28), e $W$ age em $(B,m)$; a ordem dos qubits e a escolha de quais saídas são $D$ ou $Z$ entram em $W$ (permutações são Clifford: `permMat_isCl`), e o enunciado "$W$ age só em $(m,B)$ e é $\mathbb 1$ em $R_e$" está formalizado em `entFid_hp_physical` (**resolvido na §6.31**). Para a conclusão $F_e=1/|S|$ isso é irrelevante (vale para todo Clifford em todos os $n_B+(n_B+k)$ qubits, que contém $\mathbb 1_{R_e}\otimes W$). (b) Só $\sigma\propto\mathbb 1$. (c) ~~Cota de otimalidade numérica~~ **resolvida na §6.30** (para recuperações TP). (d) Não provei que $\{H,S,\mathrm{CNOT}\}$ gera **todos** os Cliffords (não é preciso: `entFid_hp_cliffordN` vale para qualquer `IsCl`).

### 6.30 Cota de otimalidade: nenhuma recuperação supera $1/|S|$ — `Horizon/Codes/StabilizerOptimal.lean`

`THEOREM` (Lean, sem `sorry`; axiomas padrão), **condicional a `StabIso`**. Para $C:$ `StabIso k r e` e **qualquer** recuperação de Kraus $\{R_a\}$ com $\sum_aR_a^\dagger R_a=\mathbb 1$:
$$F_e(\{R_aK_c\})\ \le\ \frac1{|S|}\qquad(\texttt{StabIso.entFid\_le\_inv\_card}).$$
Junto com `entFid_petz_stabIso` (§6.27: Petz atinge $1/|S|$), Petz é ótima na família.

**Prova.** (i) $F_e=\frac1{4^k}\sum_p\Lambda_{pp}$ (§6.22), $\Lambda_{pp}=\operatorname{Tr}(P_p^\dagger\sum_iM_iP_pM_i^\dagger)/2^k$, $M_{(a,c)}=R_aK_c$ ($\sum M^\dagger M=\sum K^\dagger(\sum R^\dagger R)K=\mathbb 1$). (ii) $p\notin S^\perp$: $\mathcal N(P_p)=0$ (T2, §6.27), logo $\Lambda_{pp}=0$ para **qualquer** $R$ (`krausMap_pauli_of_not_mem`, `sum_comp_general`). (iii) $p\in S^\perp$: $\operatorname{Re}\Lambda_{pp}\le1$ por Cauchy–Schwarz em parte real: com $X=M^\dagger P$, $Y=PM^\dagger$, $\operatorname{Re}\operatorname{Tr}(X^\dagger Y)\le\frac12(\operatorname{Tr}X^\dagger X+\operatorname{Tr}Y^\dagger Y)=\operatorname{Tr}M^\dagger M$ (`re_trace_le`, de $\operatorname{Tr}(X-Y)^\dagger(X-Y)\ge0$), e $\sum_i\operatorname{Tr}M_i^\dagger M_i=2^k$ (`re_trace_sum_le`). (iv) $F_e\le|S^\perp|/4^k=1/|S|$ (SD3, `card_orthogonal_div`).

**Leitura física.** O ambiente aprende os Paulis lógicos de $S$ (T2: eles são destruídos); nenhuma recuperação traz de volta mais que a fração $|S^\perp|/4^k$ do espaço de Paulis. É a cota de otimalidade numérica da §7.49, agora teorema.

**O que NÃO está provado.** (a) ~~Petz TP~~ **resolvido na §6.32**. A hipótese é **TP**: $\sum R_a^\dagger R_a=\mathbb 1$. O mapa de Petz sozinho é só trace-nonincreasing (tem $\sum M^\dagger M=S\tau S$, projetor no suporte), então o teorema não se aplica a ele diretamente; a versão TP (completando com um Kraus no complemento do suporte) só pode **aumentar** $F_e$ e fica então $\le1/|S|$ pelo teorema e $\ge1/|S|$ pela §6.27, logo $=1/|S|$, e essa completação está formalizada na §6.32. (b) Vale para `StabIso` (inclui toda a família HP–Clifford, §6.28–6.29). (c) Só $\sigma\propto\mathbb 1$.

### 6.31 Forma física: $W$ age só em $(B,m)$ e é a identidade em $R_e$ — `Horizon/Codes/HPPhysical.lean`

`THEOREM` (Lean, sem `sorry`; axiomas padrão). `idKron nB W` $=\mathbb 1_{R_e}\otimes W$ em $n_B+n$ qubits (concatenação de qubits, `Fin.appendEquiv`). Provado: `idKron_unitary` ($W$ unitário $\Rightarrow$ $\mathbb 1\otimes W$ unitário), `idKron_isCl` ($W$ Clifford $\Rightarrow$ $\mathbb 1\otimes W$ Clifford: $(\mathbb 1\otimes W)(P_u\otimes P_v)=c\,(P_u\otimes P_{v'})(\mathbb 1\otimes W)$) e **`entFid_hp_physical`**: para $W$ Clifford unitário em $(B,m)$ ($n_B+k$ qubits),
$$V|m\rangle=(\mathbb 1_{R_e}\otimes W)\big(|\Phi\rangle_{R_eB}\otimes|m\rangle\big),\qquad F_e(\mathcal R_{\rm Petz}\circ\mathcal N)=\frac1{|S|},$$
com a saída regrupada em $R\otimes E$ ($r+e=n_B+(n_B+k)$).

**Leitura física.** É exatamente a construção de Hayden–Preskill da §7.50 (a menos da ordem dos qubits $(B,m)$ vs. $(m,B)$, que é uma permutação, e permutações são Clifford: §6.29), agora sem passar por "qualquer Clifford nos $N$ qubits".

**Ordem dos qubits** (`isCl_relabel`, `relabel_unitary`). Para qualquer reetiquetamento $\tau\in S_N$ dos qubits ($\mathbb F_2^N\to\mathbb F_2^N$, `permLin`), $P_\tau WP_\tau^\dagger$ é Clifford unitário se $W$ é (reordenar a **saída**). Para reordenar a **entrada** $(m,B)\leftrightarrow(B,m)$ o que se usa é $WP_\tau$ (um lado só), que também é Clifford por `IsCl.mul` e `permMat_isCl`; assim a ordem das entradas e das saídas não muda a hipótese de `entFid_hp_physical`.

**O que NÃO está provado.** (a) ~~A ordem $(B,m)$ contra $(m,B)$~~ a **hipótese** (Clifford unitário) está resolvida: reordenar só a entrada troca $W$ por $WP_\tau$, Clifford por `IsCl.mul` e `permMat_isCl`; `isCl_relabel` cobre a conjugação $P_\tau WP_\tau^\dagger$ (entrada e saída). Não há um corolário Lean com o enunciado já escrito na ordem $(m,B)$. (b) Só $\sigma\propto\mathbb 1$. (c) $W$ qualquer Clifford: nenhuma hipótese sobre $d$, $|E|$ ou $S$ (o tamanho de $S$ depende de $W$).

### 6.32 O mapa de Petz completado a canal TP tem $F_e=1/|S|$ — `Horizon/Codes/StabilizerPetzTP.lean`

`THEOREM` (Lean, sem `sorry`; axiomas padrão), **condicional a `StabIso`**. O Petz $M_a=sK_a^\dagger S$ é só trace-nonincreasing ($\sum M_a^\dagger M_a=\Pi=S\tau S$, projetor no suporte, `petz_tp`). `tpPetz` acrescenta $M'_j=|i_0\rangle\langle j|(\mathbb 1-\Pi)$, $j\in R$: $\sum_jM_j'^\dagger M_j'=(\mathbb 1-\Pi)^2=\mathbb 1-\Pi$ (`tpPetz_tp`, usa `IsPinvSqrt.proj_herm`, `proj_idem`), logo $\sum M^\dagger M=\mathbb 1$. Então (`StabIso.entFid_tpPetz`)
$$F_e(\{\texttt{tpPetz}_x\,K_c\})=\frac1{|S|}.$$
*Prova.* $\le$: cota de otimalidade (§6.30, o canal é TP). $\ge$: $F_e=\sum|\operatorname{Tr}M_i|^2/d^2$ só cresce ao acrescentar Kraus (`entFid_le_of_sum`) e a subfamília de Petz tem $F_e=1/|S|$ (§6.27).

**Leitura física.** Fechar o Petz para um canal verdadeiro (probabilidade 1) não muda nada: o que ele não recupera já é o teto $1/|S|$, e o suporte extra só entra com peso não negativo.

**O que NÃO está provado.** (a) A completação escolhida ($|i_0\rangle\langle j|$) é uma entre muitas; o teorema dá $F_e=1/|S|$ para ela, e a cota vale para qualquer outra. (b) Só $\sigma\propto\mathbb 1$.

### 6.33 Subálgebras: reconstruível $\Rightarrow$ comuta com o que $E$ enxerga, e o código de cópia clássica — `Horizon/Quantum/SubalgebraReconstruction.lean`

`THEOREM` (Lean, sem `sorry`; axiomas padrão `propext`, `Classical.choice`, `Quot.sound`). **Só a direção "ida" (A0) e um exemplo que separa os casos (A1)**; a volta ($\Leftarrow$) **não** está formalizada (marcos A2/A3 do plano, §22.3).

**Legenda.** $V:\mathbb C^l\to\mathbb C^r\otimes\mathbb C^e$ (`Matrix (r × e) l ℂ`). $\operatorname{seen}(y):=V^\dagger(\mathbb 1\otimes y)V$ (`seenByE`): o que $E$ enxerga, visto como operador no interior. `Reconstructible V a`: existe $R$ com $(R\otimes\mathbb 1)V=Va$ **e**, com o mesmo $R$, $(R^\dagger\otimes\mathbb 1)V=Va^\dagger$ (forma forte de Harlow, a mesma de `reconstruction_iff_blind`; não é a forma fraca $V^\dagger(R\otimes\mathbb 1)V=a$).

**Enunciados.**

* **A0** (`commute_seenByE_of_reconstructible`). Se $a$ é reconstruível, então $a$ comuta com $\operatorname{seen}(y)$ para todo $y$. **Não usa que $V$ é isometria.**
* **A1** (`copyCode_diagonal_reconstructible`, `copyCode_offdiagonal_not_reconstructible`, `copyCode_separates`). No código de cópia clássica $V\lvert i\rangle=\lvert i\rangle_R\lvert i\rangle_E$: toda matriz diagonal é reconstruível em $R$; nenhum $\lvert i\rangle\langle j\rvert$ com $i\ne j$ é; e, para $\lvert L\rvert\ge2$, não existe $\omega$ que torne $E$ cego.

**Prova de A0.** De $(R^\dagger\otimes\mathbb 1)V=Va^\dagger$, tomando o adjunto, $V^\dagger(R\otimes\mathbb 1)=aV^\dagger$. Como $(R\otimes\mathbb 1)(\mathbb 1\otimes y)=R\otimes y=(\mathbb 1\otimes y)(R\otimes\mathbb 1)$,

$$
\begin{aligned}
a\,V^\dagger(\mathbb 1\otimes y)V
&=V^\dagger(R\otimes\mathbb 1)(\mathbb 1\otimes y)V\\
&=V^\dagger(\mathbb 1\otimes y)(R\otimes\mathbb 1)V\\
&=V^\dagger(\mathbb 1\otimes y)V\,a.
\end{aligned}
$$

A prova usa o **mesmo** $R$ para $a$ e $a^\dagger$: com $R$ diferentes o argumento não fecha.

**Prova de A1.** $\operatorname{seen}(y)=\operatorname{diag}(y_{mm})$ (cada coluna de $V$ é $\lvert m\rangle\lvert m\rangle$). Positivo: $R=\operatorname{diag}(f)$ cumpre $(R\otimes\mathbb 1)V=V\operatorname{diag}(f)$; o adjunto troca $f$ por $\bar f$ e o mesmo lema vale. Negativo: com $y=\lvert i\rangle\langle i\rvert$, $\operatorname{seen}(y)=\lvert i\rangle\langle i\rvert=:D$; a entrada $(i,j)$ de $\lvert i\rangle\langle j\rvert\,D$ é $D_{jj}=0$ e a de $D\,\lvert i\rangle\langle j\rvert$ é $D_{ii}=1$, contradição se $i\ne j$. A terceira parte segue do Teorema 1 (§6.6): se $E$ fosse cego, todo operador seria reconstruível.

**Leitura física.** Aqui $E$ **enxerga** o bit $i$ (a base de cópia) e ainda assim $R$ o reconstrói: "$E$ vê algo" não impede a reconstrução, só impede a reconstrução de tudo o que **não comuta** com o que $E$ vê ($\lvert i\rangle\langle j\rvert$ muda a base). É por isso que o teorema de subálgebras não é o Teorema 1: ele mede **quais** operadores sobrevivem, não só se **todos** sobrevivem.

**Fontes (texto lido em arXiv, 2026-12-15).** Harlow, arXiv:1607.03901, Teorema 5.1 (a ida, de (2) para (3); subsistema: Teorema 4.1); Bény–Kempf–Kribs, arXiv:quant-ph/0608071, Teorema 2.

**O que NÃO está provado.** (a) **A volta** ($V^\dagger(\mathbb 1\otimes y)V\in\mathcal A'\Rightarrow$ reconstruível): pendente (A2 para fatores, A3 para somas diretas; esta usa o teorema de estrutura de álgebras de von Neumann de dimensão finita, que não sei se o Mathlib tem). (b) O enunciado é **por elemento** $a$, não por álgebra: a fonte trata álgebras $*$-fechadas e unitais. (c) Só o caso exato; sem versão aproximada. (d) Revisado pelo Opus (matemática do Lean correta, sem trivialização); a revisão humana externa continua em aberto.

## 7. Modelos numéricos e semiclássicos (Python)

Tudo aqui é `MODEL` ou verificação numérica. **Sucesso numérico não é prova.**

### 7.1 Curva de Page (`experiments/page_curve/page_curve.py`)

`MODEL`. Estado puro de Haar em $n$ qubits; após $t$ passos, $R=$ primeiros $t$ qubits, $B=$ o resto; $S(R_{\le t})$ é a entropia de emaranhamento (via SVD/decomposição de Schmidt: $S=-\sum p\log p$ com $p=\sigma^2$).

`FACT` (Page 1993; Foong–Kanno; Sánchez-Ruiz; Sen). Para $d_A\le d_B$:
$$\langle S_A\rangle=\sum_{k=d_B+1}^{d_Ad_B}\frac1k-\frac{d_A-1}{2d_B}\quad[\text{nats}].$$
Pela pureza global $S(A)=S(B)$, o caso $d_A>d_B$ é simétrico. **Leitura:** a entropia da radiação sobe até o **tempo de Page** ($d_R\approx d_B$) e depois desce; o gráfico é `page_curve.png`. O que **não** mostra: que um buraco negro real evolui assim.

### 7.2 Hayden–Preskill (`experiments/hayden_preskill/hayden_preskill.py`)

`MODEL` (Haar). Diário de $k$ qubits (emaranhado com $\mathrm{Ref}$) cai no buraco negro $B$ ($n_B$ qubits, emaranhado com radiação antiga $R_e$); uma unitária de Haar age; $D$ = $d$ qubits de radiação nova. Critério de recuperação: informação mútua
$$I(\mathrm{Ref}:D\,R_e)=k+S(DR_e)-S(Z),\qquad I=2k\iff\text{decodificável}.$$
(O máximo é $2k$, não $k$, porque $\mathrm{Ref}$ e o diário são emaranhados.) Controle: $I(\mathrm{Ref}:D)$ sem radiação antiga. `FACT` (Hayden–Preskill 2007): após o tempo de Page bastam pouco mais que $k$ qubits de radiação.

**Versão Clifford** (`--kind clifford`, `clifford_unitary`). Troca a unitária de Haar por um circuito **aleatório de portas $H$, $S$, CNOT** de profundidade $10n^2$ ($n=k+n_B$). `MODEL`: este circuito é Clifford (estados de estabilizador, $I$ inteiro em cada realização) mas **não é uniforme** no grupo de Clifford — é só um embaralhador dentro do grupo. Resultado ($k=1$, $n_B=5$, $N=20$ realizações, semente 20261210, média ± desvio-padrão amostral) para $I(\mathrm{Ref}:D\,R_e)$ em bits (máximo $2k=2$):

| $d$ | Haar | Clifford |
|---|---|---|
| 1 | $1{,}406\pm0{,}011$ | $1{,}30\pm0{,}57$ |
| 2 | $1{,}861\pm0{,}007$ | $1{,}75\pm0{,}44$ |
| 3 | $1{,}967\pm0{,}003$ | $1{,}95\pm0{,}22$ |
| 4 | $1{,}992\pm0{,}001$ | $2{,}00\pm0{,}00$ |
| 5 | $1{,}9985\pm0{,}0007$ | $2{,}00\pm0{,}00$ |

A média de Clifford segue a de Haar dentro das barras, mas com **flutuação grande por realização** (cada realização dá $I\in\{0,1,2\}$, nunca um valor intermediário) e satura em $2$ já em $d=4$ ($=k+3$) — como esperado de um código de estabilizador, onde cada Pauli lógico é recuperado por inteiro ou perdido por inteiro ($I=1$: vaza um só Pauli e sobra um bit clássico). **Limitações:** $n_B=5$ é pequeno; o circuito não é uniforme em Clifford; a escala do déficit com $d$ não foi ajustada; nada aqui diz que o decodificador é eficiente.

### 7.3 Semiclássico: escalas de Hawking (`experiments/semiclassical/exemplars.py`)

`MODEL` (Schwarzschild, corpo negro geométrico, um canal sem massa, sem fatores de corpo cinza):
$$T_H=\frac{\hbar c^3}{8\pi GMk_B},\qquad \frac{S_{BH}}{k_B}=\frac{4\pi GM^2}{\hbar c}=\frac{A}{4\ell_P^2},\qquad L=\sigma AT_H^4,\qquad t_{\rm evap}\sim\frac{5120\pi G^2M^3}{\hbar c^4}.$$
Para todos os buracos negros astrofísicos conhecidos, $T_H\ll T_{\rm CMB}$ e a luminosidade é minúscula: **nenhuma detecção de radiação de Hawking astrofísica existe**. Mais importante: reconstruir o interior pede o **estado quântico conjunto** da radiação ($\sim10^{77}$ bits para $1\,M_\odot$), não um espectro.

### 7.4 Tempo de Page para exemplares (`experiments/semiclassical/page_time.py`)

`MODEL`, com três hipóteses explícitas:
* **H1** evaporação lenta $\dot M=-\kappa/M^2\Rightarrow M(t)=M_0(1-t/t_{\rm evap})^{1/3}$;
* **H2** a radiação carrega entropia $\Delta S_{\rm rad}=\eta\,\Delta S_{BH}$ ($\eta=4/3$ para corpo negro 3D; **parâmetro**, não resultado);
* **H3** tempo de Page: $S_{\rm rad}(t)=S_{BH}(t)$.

*Derivação.* $S_{\rm rad}=\eta(S_0-S)$ e $S_{\rm rad}=S$ dão $S_P/S_0=\eta/(1+\eta)$. Como $S\propto M^2$:
$$\frac{M_P}{M_0}=\sqrt{\frac{\eta}{1+\eta}},\qquad \tau_P=\frac{t_P}{t_{\rm evap}}=1-\Big(\frac{\eta}{1+\eta}\Big)^{3/2}\ (\text{pois }M^3=M_0^3(1-\tau)).$$
Para $\eta=4/3$: $\tau_P=1-(4/7)^{3/2}\approx0{,}57$. **Independe de $M_0$**: a curva em função da fração evaporada é universal dentro de H1–H3; só a conversão para anos depende do objeto. É uma previsão **condicional** (a evaporação ser unitária e embaralhadora), não uma observação.

### 7.5 Recuperação: espelho numérico da seção 6 (`experiments/petz_numerics/recovery.py`)

Cada função Python tem contrapartida direta no Lean:

| Python | Lean | O que confere |
|---|---|---|
| `kraus_ops`, `channel` | `kraus`, `chan` (RC1) | $\mathcal N(\rho)=\sum K_a\rho K_a^\dagger$ |
| `complementary` | `chanC` | $(\mathcal N^c\rho)_{ab}=\operatorname{Tr}(K_a\rho K_b^\dagger)$ |
| `knill_laflamme_defect` | `KnillLaflamme` | $\max_Y\lVert V^\dagger(\mathbb 1\otimes Y)V-\tfrac{\operatorname{Tr}}{\lvert L\rvert }\mathbb 1\rVert$ (0 ⇔ cego) |
| `exact_recovery_kraus` | RC3–RC9 | **a mesma construção**: $\omega^T=U\Lambda U^\dagger$, $F_s$, $M_s=F_s^\dagger/\sqrt{\lambda_s}$, $M'_j=\lvert l_0\rangle\langle j\rvert (\mathbb 1-P)$ |
| `recovery_residuals` | RC9, RC10 | resíduo de $\sum M^\dagger M-\mathbb 1$ e de $\mathcal R\mathcal N(\rho)-\rho$ |
| `reconstruct_operator`, `reconstruction_residuals` | RO3 | $O_R=\sum_iM_i^\dagger O_LM_i$; resíduos de $(O_R\otimes\mathbb 1)V-VO_L$ e da versão com adjuntas (0 em código cego; $>0$ com 3 qubits no ambiente, usando Petz como melhor recuperador) |

*Código de 5 qubits* `[[5,1,3]]` (`five_qubit_code`): estabilizadores $XZZXI$ e deslocamentos cíclicos; $|0_L\rangle\propto\prod_i\frac{\mathbb 1+S_i}{2}|00000\rangle$, $|1_L\rangle=\bar X|0_L\rangle$ com $\bar X=XXXXX$. Resultado numérico (verificado nos testes): **todo** conjunto $E$ de $\le2$ qubits é cego (defeito $\sim10^{-16}$); com 3 qubits não ($0{,}125$). Consistente com distância 3 (corrige apagamento de 2 qubits).

*Mapa de Petz* (`petz_kraus`), com $\sigma=\mathbb 1/|L|$:
$$\mathcal R_{\sigma,\mathcal N}(X)=\sigma^{1/2}\,\mathcal N^\dagger\!\big(\mathcal N(\sigma)^{-1/2}X\,\mathcal N(\sigma)^{-1/2}\big)\sigma^{1/2},$$
com pseudo-inversa no suporte. Como $\mathcal N^\dagger(A)=\sum_aK_a^\dagger AK_a$, os Kraus são $M_a=\sigma^{1/2}K_a^\dagger\mathcal N(\sigma)^{-1/2}$.

*Fidelidade de emaranhamento* (`entanglement_fidelity`): para um canal com Kraus $\{A_k\}$ e entrada máxima emaranhada, $F_e=\sum_k|\operatorname{Tr}A_k|^2/|L|^2$; aqui $A=M_iK_a$.

*Resultado qualitativo (Haar, $|L|=2$, $|E|=4$).* A fidelidade do Petz cresce com $\dim R$: ≈0,25 ($\dim R=1$), 0,82 (8), 0,96 (32); o defeito de Knill–Laflamme cai na mesma direção. No modelo de Haar o complemento só é **aproximadamente** cego (erro $\sim\sqrt{|L||E|/|R|}$). Isso é um comportamento numérico, **não** teorema.

### 7.6 Figuras (reprodutíveis: `make figures`)

![Figura 1](figuras/fig1_petz_vs_R.png)

**Figura 1.** Mapa de Petz com $\sigma=\mathbb 1/|L|$ sobre isometrias de Haar $V:\mathbb C^2\to\mathbb C^{|R|}\otimes\mathbb C^{|E|}$. (a) Infidelidade de emaranhamento $1-F_e$; (b) defeito de Knill–Laflamme. Pontos: média de $N=20$ realizações (semente 2026); barras: desvio-padrão amostral. A linha pontilhada $\propto1/|R|$ é **guia visual**, não ajuste. Leitura: com $|E|$ fixo, a recuperação melhora com $|R|$ e piora com $|E|$, como esperado de um complemento que só é *aproximadamente* cego (`MODEL`, comportamento numérico; o expoente não foi derivado aqui).

![Figura 2](figuras/fig2_five_qubit.png)

**Figura 2.** Código $[[5,1,3]]$, todos os subconjuntos $E$ de cada tamanho. (a) Defeito de KL máximo: zero numérico para $|E|\le2$, $>0$ para $|E|\ge3$. (b) $F_e$ do Petz (mín. em barra, máx. em ponto; coincidem): $F_e=1$ onde o complemento é cego (consistente com RC10), $F_e=1/4$ caso contrário.

![Figura 3](figuras/fig3_page_time.png)

**Figura 3.** Tempo de Page sob H1–H3 em função do parâmetro $\eta$ (seção 7.4). Curvas analíticas, não simulação. O ponto marca $\eta=4/3$, $t_P/t_{\rm evap}\approx0{,}57$.

### 7.7 Escala do defeito HS para isometrias de Haar (`haar_hs_scaling`, `loglog_slope`)

`MODEL` (numérico; **não** é teorema). Para $V$ de Haar $\mathbb C^{|L|}\to\mathbb C^{|R|}\otimes\mathbb C^{|E|}$ e $\omega=\mathcal N^c(\mathbb 1/|L|)$, mede-se $\varepsilon_{\rm HS}$, a norma de operador HS→HS de $D_C$ (a mesma $\varepsilon$ de `ApproxBlind`, seção 6.12; igual à de `ApproxKL` por AK2).

![Figura 5](figuras/fig5_haar_hs_scaling.png)

**Figura 5.** $|L|=2$, $|E|\in\{2,4,8\}$, $|R|=2,\dots,64$; pontos = média de $N=20$ realizações (semente 2026), barras = desvio-padrão amostral ($\mathrm{ddof}=1$). Ajuste de mínimos quadrados em log–log (ajuste **empírico**, não derivação): inclinações $-0{,}52$, $-0{,}50$, $-0{,}50$. A linha pontilhada $\propto|R|^{-1/2}$ é **guia visual**.

**Leitura.** Empiricamente $\varepsilon_{\rm HS}\approx 1{,}2\,|R|^{-1/2}$ para $|L|=2$, **quase independente de $|E|$** nesta faixa. O teste `test_haar_hs_defect_decays_like_inverse_sqrt_r` só exige inclinação em $(-0{,}65,-0{,}35)$ e monotonicidade.

**Limitações.** Só $|L|=2$ e $|E|\le8$: a independência de $|E|$ pode não persistir para $|E|\gg|R|$ nem para $|L|$ maior; a constante $1{,}2$ é ajuste, o expoente $-1/2$ **não** foi derivado (a heurística de flutuação de matrizes de Haar o sugere, mas não foi provada aqui). A norma é HS→HS: converter em garantia de recuperação em traço exige a fase 2 (seção 6.12), ainda pendente.

### 7.8 Dependência em $|E|$ e $|L|$ do defeito HS de Haar (`fig_haar_l_e`)

`MODEL` (numérico; **não** é teorema). Mesma $\varepsilon_{\rm HS}$ da §7.7.

![Figura 6](figuras/fig6_haar_l_e.png)

**Figura 6.** $N=8$ realizações por ponto (semente 7), barras = desvio-padrão amostral ($\mathrm{ddof}=1$). (a) $|L|=2$, $|R|\in\{2,4\}$, $|E|=2,\dots,32$: $\varepsilon_{\rm HS}$ **não cai a zero** com $|E|$ crescente; **satura** perto de $|R|^{-1/2}$ (linhas pontilhadas = guia visual). Medidas isoladas adicionais ($|R|=2$): $|E|=64\to0{,}717\pm0{,}004$, $|E|=128\to0{,}713\pm0{,}002$ ($N=8$), vs. $1/\sqrt2=0{,}707$. (b) $|R|=16$, $|E|=4$, $|L|=2,4,8$: $0{,}30,\ 0{,}44,\ 0{,}69$, crescendo aproximadamente como $\sqrt{|L|/|R|}$ (guia visual; o ajuste não é exato).

**Leitura (hipótese, não provada).** Em HS, $\varepsilon_{\rm HS}\approx c\sqrt{|L|/|R|}$ com $c\lesssim1$, e a dependência em $|E|$ é fraca. Isso **não** contradiz Page: a norma HS é cega a $|E|$ porque $\lVert X\rVert_1\le\sqrt{d}\,\lVert X\rVert_F$ (seção 6.12). Convertida pela desigualdade (informalmente), a cota em traço fica $\sim\sqrt{|E|}\,\varepsilon_{\rm HS}\sim\sqrt{|E||L|/|R|}$, que só é pequena para $|R|\gg|E||L|$ — a condição de Page/Hayden–Preskill. Ou seja, **o fator $\sqrt d$ da conversão HS→traço carrega a física**; por isso a fase 2 (norma de traço) é necessária, e a HS sozinha não serve como critério de recuperação.

**Limitações.** $N=8$ é pequeno (barras grandes para $|R|=2$); $|L|\le8$, $|R|\le16$ em (b); a conversão para traço é uma **cota superior** informal, não um valor medido.

### 7.9 Petz vs. canal dual em Haar (`petz_vs_dual_table`)

`MODEL` (numérico). Compara dois recuperadores para a mesma $V$ de Haar ($\lvert L\rvert=2$, $\omega=\mathcal N^c(\mathbb 1/\lvert L\rvert)$): o **mapa de Petz** com $\sigma=\mathbb 1/\lvert L\rvert$ (CPTP, §6.8) e o **canal dual** $\tau^{-1}\mathcal N^\dagger$ (CP, não TP, §6.14). Métrica: $\lVert\rho\mapsto\mathcal R(\mathcal N(\rho))-\rho\rVert_{HS\to HS}$. $N=10$ realizações, semente 2026, média ± desvio-padrão amostral:

| $\lvert E\rvert$ | $\lvert R\rvert$ | Petz | dual | dual/Petz |
|---|---|---|---|---|
| 2 | 16 | $0{,}077\pm0{,}026$ | $0{,}174\pm0{,}064$ | 2,3 |
| 2 | 32 | $0{,}031\pm0{,}015$ | $0{,}084\pm0{,}040$ | 2,7 |
| 2 | 64 | $0{,}020\pm0{,}011$ | $0{,}051\pm0{,}024$ | 2,6 |
| 2 | 128 | $0{,}007\pm0{,}003$ | $0{,}023\pm0{,}011$ | 3,3 |
| 4 | 16 | $0{,}149\pm0{,}028$ | $0{,}331\pm0{,}058$ | 2,2 |
| 4 | 32 | $0{,}078\pm0{,}016$ | $0{,}178\pm0{,}030$ | 2,3 |
| 4 | 64 | $0{,}036\pm0{,}008$ | $0{,}086\pm0{,}016$ | 2,4 |
| 4 | 128 | $0{,}018\pm0{,}004$ | $0{,}046\pm0{,}012$ | 2,6 |

**Leitura.** Petz é **2–3× mais preciso** que o dual (razões de médias; com barras que se sobrepõem em alguns pontos, então a ordem é robusta mas o fator é aproximado) **e** é CPTP; ambos decaem como $\sim\lvert R\rvert^{-1}$. No $[[5,1,3]]$ cego ($\lvert E\rvert=2$ qubits) os dois têm erro $<10^{-9}$. Isto é **evidência numérica**, não teorema: **não** há cota de Lean para o erro de Petz aproximado (a perturbação de $\mathcal N(\sigma)^{-1/2}$ exige gap espectral, §6.14/DR7). **Limitações:** $\lvert L\rvert=2$, $N=10$, $\lvert R\rvert\le128$; a métrica é HS→HS, não fidelidade/traço.

### 7.10 O termo linear de DR6 em função de $\lvert L\rvert$ (`delta_over_eps2_table`)

`MODEL`. Testa a **conjectura** da §6.14 ($\delta=\lVert D_{KL}(\omega^\dagger)\rVert_F\sim\varepsilon^2$) variando $\lvert L\rvert$. Haar, $\lvert E\rvert=2$, $N=8$ realizações, semente 2026 (média ± desvio-padrão amostral; última coluna = $\delta/(\varepsilon\lVert\omega\rVert_F)$, a fração da cota DR5 que o termo linear realmente ocupa):

| $\lvert L\rvert$ | $\lvert R\rvert$ | $\delta/\varepsilon^2$ | $\delta/(\varepsilon\lVert\omega\rVert_F)$ |
|---|---|---|---|
| 2 | 16 | $0{,}22\pm0{,}14$ | $0{,}092$ |
| 2 | 32 | $0{,}27\pm0{,}30$ | $0{,}079$ |
| 2 | 64 | $0{,}27\pm0{,}14$ | $0{,}063$ |
| 3 | 16 | $0{,}15\pm0{,}06$ | $0{,}097$ |
| 3 | 32 | $0{,}16\pm0{,}12$ | $0{,}073$ |
| 3 | 64 | $0{,}17\pm0{,}08$ | $0{,}057$ |
| 4 | 16 | $0{,}12\pm0{,}07$ | $0{,}092$ |
| 4 | 32 | $0{,}13\pm0{,}05$ | $0{,}076$ |
| 4 | 64 | $0{,}10\pm0{,}07$ | $0{,}043$ |

**Leitura.** $\delta/\varepsilon^2$ fica **aproximadamente constante** em $\lvert R\rvert$ ($\approx0{,}1$–$0{,}3$) e **não cresce** com $\lvert L\rvert$, enquanto $\delta/(\varepsilon\lVert\omega\rVert_F)$ **cai** com $\lvert R\rvert$ (de $\approx0{,}09$ a $\approx0{,}05$): o termo linear ocupa só ~5–10% da cota DR5 e essa fração diminui. Consistente com $\delta\approx c\,\varepsilon^2$, $c\lesssim0{,}3$.

**Limitações.** As barras são **grandes** (30–110% da média: $N=8$ é pouco) e $\lvert R\rvert\le64$, $\lvert E\rvert=2$ só; a constante $c$ não é determinada com precisão; isto é **evidência**, não prova — a conjectura de que $\delta=O(\varepsilon^2)$ continua sem demonstração (§6.14).

### 7.11 A cota $\lvert E\rvert$ de `approxBlind_step` é frouxa? (`step_blind_ratio_table`)

`MODEL`. Mede $\varepsilon'/\varepsilon$ (cegueira HS depois/antes de um passo de emissão, §6.15) para $V$ Haar $L\to R\otimes B$ ($\lvert L\rvert=2$, $\lvert B\rvert=\lvert E\rvert$) e $U:B\to R'\otimes B'$ Haar. $N=20$ realizações por linha, semente 2026, média ± desvio-padrão amostral. A cota provada é $\varepsilon'/\varepsilon\le\lvert E\rvert$.

| $\lvert E\rvert$ | $\lvert R'\rvert$ | $\lvert B'\rvert$ | $\lvert R\rvert$ | $\varepsilon'/\varepsilon$ | cota $\lvert E\rvert$ |
|---|---|---|---|---|---|
| 4 | 2 | 2 | 8 | $0{,}73\pm0{,}11$ | 4 |
| 4 | 2 | 2 | 32 | $0{,}76\pm0{,}16$ | 4 |
| 8 | 2 | 4 | 8 | $0{,}75\pm0{,}08$ | 8 |
| 8 | 2 | 4 | 32 | $0{,}77\pm0{,}09$ | 8 |
| 8 | 4 | 2 | 8 | $0{,}53\pm0{,}14$ | 8 |
| 8 | 4 | 2 | 32 | $0{,}60\pm0{,}10$ | 8 |
| 4 | 4 | 1 | 8, 32 | $\approx10^{-15}$ | 4 |

**Leitura.** Em Haar a razão é $<1$: o passo **não piora** a cegueira, e a cota $\lvert E\rvert$ é frouxa por um fator $\approx5$–$15$ ($4/0{,}76$ a $8/0{,}53$). Quanto menor o novo ambiente $\lvert B'\rvert$, menor a razão (último caso: $\lvert B'\rvert=1$ ⇒ $\varepsilon'=0$ trivialmente, pois $\mathcal N^c$ é constante).

![Figura 7](figuras/fig7_emission_step.png)

**Figura 7.** (a) $\varepsilon'/\varepsilon$ medido ($\lvert E\rvert=4,\dots,32$, $\lvert R'\rvert=2$, $\lvert B'\rvert=\lvert E\rvert/2$; fica em $\approx0{,}7$–$0{,}8$, **sem crescer com $\lvert E\rvert$**, enquanto a cota cresce linearmente; Haar, $N=10$, semente 11, barras = desvio-padrão amostral, $\mathrm{ddof}=1$) contra a cota provada $\lvert E\rvert$ (tracejado, escala log–log). (b) máximo numérico da norma em traço nulo (§7.12; 4 sementes de L-BFGS, desvio $<10^{-6}$) contra o guia visual $\sqrt{\lfloor\lvert E\rvert^2/2\rfloor/\lvert E\rvert}$ (pontilhado, ajuste, **não** teorema) e a cota $\lvert E\rvert$. Figura não é prova.

**Limitações.** Só Haar (caso típico); a cota é pior-caso e **não** foi mostrado que $\varepsilon'\le\varepsilon$ em geral — um $U$ adversarial pode ficar mais perto de $\lvert E\rvert$ (não testado). Poucos parâmetros, $N=20$.

### 7.12 Norma do canal de emissão em matrizes de traço nulo (`max_traceless_norm`)

`MODEL` (otimização numérica, **não** prova). O defeito $D_C(\rho)=\mathcal N^c(\rho)-\operatorname{Tr}(\rho)\omega$ tem **traço nulo** (porque $\operatorname{Tr}\mathcal N^c(\rho)=\operatorname{Tr}\rho$). Logo, no passo de emissão (§6.15), $\varepsilon'\le\lVert\Phi|_{\mathrm{tl}}\rVert_{HS\to HS}\,\varepsilon$, onde $\Phi(X)=\sum_jK_jXK_j^\dagger$ e "tl" = matrizes de traço nulo. A prova de `approxBlind_step` usa $\lVert\Phi\rVert\le\lvert E\rvert$ sem explorar o traço nulo. Pergunta: quanto vale $\sup_U\lVert\Phi_U|_{\rm tl}\rVert$?

Busca por L-BFGS sobre isometrias $U:E\to R'\otimes E'$ ($\lvert R'\rvert=\lvert E'\rvert=\lvert E\rvert$), 8 sementes por linha (semente-base 2026); o desvio-padrão amostral entre os ótimos locais é $<10^{-6}$ em todas as linhas, isto é, todas as sementes convergiram ao **mesmo** valor:

| $\lvert E\rvert$ | máx. encontrado | $\sqrt{\lfloor\lvert E\rvert^2/2\rfloor/\lvert E\rvert}$ | cota provada $\lvert E\rvert$ |
|---|---|---|---|
| 2 | $1{,}0000$ | $1{,}0000$ | 2 |
| 3 | $1{,}1547$ | $1{,}1547$ | 3 |
| 4 | $1{,}4142$ | $1{,}4142$ | 4 |
| 5 | $1{,}5492$ | $1{,}5492$ | 5 |
| 6 | $1{,}7321$ | $1{,}7321$ | 6 |

**Leitura.** O máximo numérico coincide com $\sqrt{\lfloor\lvert E\rvert^2/2\rfloor/\lvert E\rvert}\approx\sqrt{\lvert E\rvert/2}$ nos cinco tamanhos testados (fórmula **ajustada aos dados**, não derivada). Se isso valesse em geral, a cota de `approxBlind_step` melhoraria de $\lvert E\rvert$ para $\approx\sqrt{\lvert E\rvert/2}$ — **conjectura**, ainda não provada em Lean.

**Independência de $\lvert R'\rvert,\lvert E'\rvert$ (verificação adicional).** Mesma busca (6 reinícios, semente 2026; desvio entre sementes $<10^{-7}$) variando as dimensões de saída:

| $\lvert E\rvert$ | $(\lvert R'\rvert,\lvert E'\rvert)$ | máximo |
|---|---|---|
| 2 | (4,2), (2,4), (3,3) | $1{,}0000$ nos três |
| 3 | (2,3), (6,3), (3,6) | $1{,}1547$ nos três |
| 4 | (2,2), (8,2), (2,8) | $1{,}4142$ nos três |

Nos tamanhos testados o máximo depende só de $\lvert E\rvert$. Isso **não** vale em geral: pelo teorema `approxBlind_step_sqrt` (§6.15) a razão é $\le\sqrt{\lvert R'\rvert}$, então para $\lvert E\rvert=8$, $\lvert R'\rvert=2$ ela não passa de $\sqrt2$, abaixo dos $2$ da fórmula. A fórmula só pode valer se $\lvert R'\rvert\ge\lceil\lvert E\rvert/2\rceil$ e $\lvert E'\rvert\ge2$, o que todas as linhas da tabela satisfazem. Em particular, para $\lvert E\rvert=2$ **nenhuma** isometria $E\to R'\otimes E'$ testada expande a norma HS em traço nulo (suporte numérico ao exercício 5 do guia; **não** é prova). Mesmas limitações: otimização local, poucos tamanhos.

**Limitações.** Otimização local: o valor é um **limite inferior** do supremo; só $\lvert R'\rvert=\lvert E'\rvert=\lvert E\rvert\le6$; a fórmula é um ajuste a 5 pontos.

### 7.13 Por que Haar não é o pior caso: não-unitalidade (`haar_vs_worst_emission`)

`MODEL`. Pergunta deixada na §7.12: o pior $U$ (que atinge $\sup\lVert\Phi_U|_{\rm tl}\rVert$) difere de um $U$ Haar em quê? Mede-se a **não-unitalidade** $\nu(\Phi)=\lVert\Phi(\mathbb 1)-\mathbb 1\rVert_F/\sqrt{\lvert E\rvert}$ ($\nu=0\Leftrightarrow\Phi$ unital) e a norma em traço nulo, com $\lvert R'\rvert=\lvert E'\rvert=\lvert E\rvert$. Haar: $N=30$ isometrias, semente 2026 (média ± desvio-padrão amostral); pior: melhor de 4 reinícios de L-BFGS.

| $\lvert E\rvert$ | $\lVert\Phi\vert_{\rm tl}\rVert$ Haar | $\nu$ Haar | $\lVert\Phi\vert_{\rm tl}\rVert$ pior | $\nu$ pior |
|---|---|---|---|---|
| 2 | $0{,}85\pm0{,}15$ | $0{,}39\pm0{,}22$ | $1{,}000$ | $\approx0$ |
| 3 | $0{,}89\pm0{,}04$ | $0{,}43\pm0{,}12$ | $1{,}155$ | $0{,}82$ |
| 4 | $0{,}86\pm0{,}04$ | $0{,}40\pm0{,}08$ | $1{,}414$ | $1{,}00$ |
| 5 | $0{,}79\pm0{,}04$ | $0{,}38\pm0{,}05$ | $1{,}549$ | $1{,}26$ |

**Leitura (observação, não teorema).** Para $\lvert E\rvert\ge3$ o pior $U$ é **fortemente não-unital** ($\nu\gtrsim0{,}8$, crescendo com $\lvert E\rvert$; para $\lvert E\rvert=4$, $\Phi(\mathbb 1)$ tem autovalores $\{0,0,2,2\}$: o canal comprime a identidade num subespaço de dimensão $\lvert E\rvert/2$) e o maximizador é hermitiano com $X\propto$ (identidade com sinais $\pm$ em dois blocos); Haar tem $\nu\approx0{,}4$ constante e norma $<1$. Ou seja, o caso típico não explora a compressão; ela precisa de $U$ **finamente ajustado** (de medida nula entre as isometrias). Para $\lvert E\rvert=2$ o pior caso é unital (norma 1, canal unitário), onde nenhuma expansão é possível.

**Limitações.** Só $\lvert R'\rvert=\lvert E'\rvert=\lvert E\rvert\le5$; o pior caso é limite inferior (otimização local); não derivei a fórmula de $\nu_{\rm pior}$ (valores $\sqrt{2/3},1,\sqrt{8/5}$ são o que saiu, sem ajuste proposto). A explicação "compressão da identidade" é **hipótese** apoiada nos autovalores de $\Phi(\mathbb 1)$ em $\lvert E\rvert\le4$.

### 7.14 Conferência numérica da saturação de $\sqrt{\lvert R'\rvert}$ (`emission_saturation_ratio`)

`MODEL` (conferência de uma identidade algébrica, §6.15). $U$ unitária Haar com $\lvert E\rvert=\lvert R'\rvert\lvert E'\rvert$, $Z=\mathrm{diag}(1,-1,0,\dots)$, $X=U^\dagger(\mathbb 1_{R'}\otimes Z)U$. Razão $\lVert\Phi(X)\rVert_F/\lVert X\rVert_F$ (semente 1; uma realização, pois a identidade é exata, sem variação estatística):

| $\lvert R'\rvert$ | $\lvert E'\rvert$ | $\lvert E\rvert$ | razão | $\sqrt{\lvert R'\rvert}$ | $\lvert\operatorname{Tr}X\rvert$ |
|---|---|---|---|---|---|
| 2 | 2 | 4 | $1{,}41421$ | $1{,}41421$ | $10^{-15}$ |
| 3 | 2 | 6 | $1{,}73205$ | $1{,}73205$ | $10^{-15}$ |
| 4 | 3 | 12 | $2{,}00000$ | $2{,}00000$ | $10^{-16}$ |
| 8 | 2 | 16 | $2{,}82843$ | $2{,}82843$ | $10^{-16}$ |

**Leitura.** Confirma, até precisão de máquina, que a constante $\sqrt{\lvert R'\rvert}$ de `hsNorm_kraus_sum_le_sqrt` é atingida pelo operador (em matrizes de traço nulo) quando $U$ é unitária. Note que, em $\lvert E\rvert=16$, a cota provada $\lvert E\rvert=16$ de `approxBlind_step` é frouxa por $16/2{,}83\approx5{,}7$, e a nova é exata para o operador.

**Limitações.** É a conferência de uma identidade, não evidência estatística; não diz nada sobre $V$ concretos (ver §6.15).

### 7.15 Um código explícito que satura $\sqrt{\lvert R'\rvert}$ (`saturating_code`)

`MODEL` + esboço analítico. $\lvert L\rvert=2$, $R=\mathbb C^{n}$, $E=R'\otimes E'=\mathbb C^{n}\otimes\mathbb C^2$ (então $\lvert R'\rvert=n$, $\lvert E'\rvert=2$), $V\lvert m\rangle=n^{-1/2}\sum_k\lvert k\rangle_R\otimes\lvert k,m\rangle_E$ ($V^\dagger V=\mathbb 1$). Passo de emissão com $U=\mathrm{id}:E\to R'\otimes E'$ (unitária).

| $n=\lvert R'\rvert$ | $\varepsilon$ | $\varepsilon'$ | $\varepsilon'/\varepsilon$ | $\sqrt{\lvert R'\rvert}$ |
|---|---|---|---|---|
| 2 | $0{,}70711$ | $1{,}00000$ | $1{,}41421$ | $1{,}41421$ |
| 3 | $0{,}57735$ | $1{,}00000$ | $1{,}73205$ | $1{,}73205$ |
| 4 | $0{,}50000$ | $1{,}00000$ | $2{,}00000$ | $2{,}00000$ |
| 8 | $0{,}35355$ | $1{,}00000$ | $2{,}82843$ | $2{,}82843$ |
| 16 | $0{,}25000$ | $1{,}00000$ | $4{,}00000$ | $4{,}00000$ |

Resultado numérico (determinístico, sem amostragem): $\varepsilon=n^{-1/2}$, $\varepsilon'=1$, logo $\varepsilon'/\varepsilon=\sqrt n=\sqrt{\lvert R'\rvert}$ **exatamente** (até $10^{-15}$).

**Cálculo analítico (no papel; não em Lean).** Os $\lvert k\rangle_R$ são ortonormais, então $\mathcal N^c(\rho)=\operatorname{Tr}_R(V\rho V^\dagger)=\frac1n\sum_k\lvert k\rangle\!\langle k\rvert\otimes\rho=\frac{\mathbb 1_n}{n}\otimes\rho$ ($E$ guarda uma cópia **perfeita** de $\rho$, tensorizada com o estado maximamente misto de $R'$). Com $\omega=\mathcal N^c(\mathbb 1/2)=\frac{\mathbb 1_n}{n}\otimes\frac{\mathbb 1_2}{2}$: $D_C(\rho)=\frac{\mathbb 1_n}{n}\otimes(\rho-\operatorname{Tr}\rho\,\mathbb 1_2/2)$ e $\lVert\mathbb 1_n/n\rVert_F=n^{-1/2}$, logo $\varepsilon=n^{-1/2}\sup_\rho\lVert\rho-\operatorname{Tr}\rho\,\mathbb 1/2\rVert_F/\lVert\rho\rVert_F=n^{-1/2}$ (supremo $=1$, em $\rho$ de traço nulo). Depois da emissão $E=R'\otimes E'$ é dividido: $B'=E'$ fica com $\mathcal N^{c\prime}(\rho)=\rho$, então $\varepsilon'=1$. **A cegueira em HS é enganosa aqui**: o fator $\lVert\mathbb 1_n/n\rVert_F=n^{-1/2}$ torna $E$ "quase cego" em HS apesar de conter uma cópia perfeita — é o mesmo fenômeno do fator $\sqrt d$ de HS→traço (§6.12, §7.8): em norma de traço $\lVert\mathbb 1_n/n\otimes\delta\rVert_1=\lVert\delta\rVert_1$ **não** cai com $n$.

**Leitura.** A constante $\sqrt{\lvert R'\rvert}$ de `approxBlind_step_sqrt` **é atingida por um código concreto**, não só pelo operador (§6.15): o passo de emissão pode converter um complemento quase cego ($\varepsilon=n^{-1/2}$) em um complemento que guarda tudo ($\varepsilon'=1$). É o análogo, no modelo, de "emitir exatamente a parte do ambiente que carrega a coerência".

**Limitações.** O cálculo de $\varepsilon$ e $\varepsilon'$ está no papel e confere com a numérica, mas não foi formalizado em Lean; é um único código (não genérico); a constante $\lvert E\rvert=2n$ de `approxBlind_step` dá $2n$ aqui, ou seja, a cota $\sqrt{\lvert R'\rvert}$ é melhor por $2\sqrt n$.

### 7.16 Cegueira em norma de traço: Haar vs. código saturante (`trace_blindness_lower`)

`MODEL`. Estima $\varepsilon_1=\sup_\rho\lVert\mathcal N^c(\rho)-\operatorname{Tr}\rho\,\omega\rVert_1/\lVert\rho\rVert_1$ **por baixo**, amostrando $\rho=\lvert\psi\rangle\!\langle\psi\rvert-\lvert\phi\rangle\!\langle\phi\rvert$ ($\psi\perp\phi$ aleatórios, $\lVert\rho\rVert_1=2$); amostragem só dá **limite inferior** do supremo. $\lvert L\rvert=2$.

*Código saturante (§7.15)*, 200 estados, semente 1:

| $n=\lvert R\rvert$ | $\lvert E\rvert$ | $\varepsilon_{\rm HS}$ | $\varepsilon_1\ (\ge)$ | $\sqrt{\lvert E\rvert}\,\varepsilon_{\rm HS}$ |
|---|---|---|---|---|
| 2 | 4 | $0{,}707$ | $1{,}000$ | $1{,}414$ |
| 4 | 8 | $0{,}500$ | $1{,}000$ | $1{,}414$ |
| 8 | 16 | $0{,}354$ | $1{,}000$ | $1{,}414$ |
| 16 | 32 | $0{,}250$ | $1{,}000$ | $1{,}414$ |

*Haar*, $\lvert E\rvert=2$, $N=8$ realizações × 100 estados, semente 5 (média ± desvio-padrão amostral):

| $\lvert R\rvert$ | $\varepsilon_{\rm HS}$ | $\varepsilon_1\ (\ge)$ |
|---|---|---|
| 4 | $0{,}62\pm0{,}07$ | $0{,}62\pm0{,}07$ |
| 16 | $0{,}31\pm0{,}05$ | $0{,}30\pm0{,}05$ |
| 64 | $0{,}15\pm0{,}03$ | $0{,}148\pm0{,}030$ |

**Leitura.** (i) No código saturante $\varepsilon_{\rm HS}\to0$ ($n^{-1/2}$) mas $\varepsilon_1\ge1$ **não depende de $n$** (cálculo: $\lVert\tfrac{\mathbb 1_n}{n}\otimes\delta\rVert_1=\lVert\delta\rVert_1$): a cegueira em HS **não implica** cegueira em traço; a razão $\varepsilon_1/\varepsilon_{\rm HS}\approx\sqrt n$ fica abaixo do fator $\sqrt{\lvert E\rvert}=\sqrt{2n}$ da conversão $\lVert\cdot\rVert_1\le\sqrt d\lVert\cdot\rVert_F$ (§6.12) — consistente: como $\rho$ tem traço nulo, $\lVert\rho\rVert_F=\lVert\rho\rVert_1/\sqrt2$, a conversão dá $\varepsilon_1\le\sqrt{\lvert E\rvert/2}\,\varepsilon_{\rm HS}=\sqrt n\,\varepsilon_{\rm HS}$, e o código a **satura**. Vale a condição de Page ($\lvert R\rvert\gg\lvert E\rvert\lvert L\rvert$)? Aqui $\lvert R\rvert=n\ll\lvert E\rvert\lvert L\rvert=4n$: **não vale**, e de fato não há recuperação. (ii) Em Haar com $\lvert E\rvert=2$ pequeno, $\varepsilon_1\approx\varepsilon_{\rm HS}$ (também o máximo permitido, $\sqrt{\lvert E\rvert/2}=1$), ambos $\sim\lvert R\rvert^{-1/2}$.

**Limitações.** $\varepsilon_1$ é só cota **inferior** (amostragem de $\rho$ de traço nulo específicos); sem barras no código saturante (determinístico); Haar só $\lvert E\rvert=2$; **não** testa a cota superior em traço (que exigiria a fase 2 em Lean).

### 7.17 Conferência numérica de `dual_recovery_trace` (`dual_trace_check`)

`MODEL` (verificação de uma cota **provada**; não a prova). $\lvert L\rvert=2$, Haar, $N=6$ realizações × 40 estados puros, semente 2026 e 1 (média ± desvio-padrão amostral do erro máximo; cota calculada com $\varepsilon=\varepsilon_{\rm KL}$ de cada $V$). Erro $=\max_\rho\lVert\tau^{-1}\mathcal N^\dagger\mathcal N(\rho)-\rho\rVert_1$ (limite inferior do pior caso).

| $\lvert E\rvert$ | $\lvert R\rvert$ | erro (traço) | cota provada | cota/erro |
|---|---|---|---|---|
| 2 | 16 | $0{,}194\pm0{,}036$ | $2{,}70$ | $13{,}9$ |
| 2 | 64 | $0{,}062\pm0{,}029$ | $0{,}97$ | $15{,}7$ |
| 2 | 256 | $0{,}0175\pm0{,}0059$ | $0{,}51$ | $28{,}9$ |
| 4 | 16 | $0{,}428\pm0{,}081$ | $3{,}29$ | $7{,}7$ |
| 4 | 64 | $0{,}095\pm0{,}010$ | $1{,}31$ | $13{,}7$ |
| 4 | 256 | $0{,}0267\pm0{,}0039$ | $0{,}56$ | $20{,}8$ |

$[[5,1,3]]$ com 1 qubit no ambiente (recuperação exata): erro $4\times10^{-16}$, $\varepsilon=0$.

**Leitura.** A cota **vale em todas as realizações** e é frouxa por $8$–$29\times$; o erro real cai $\approx\lvert R\rvert^{-1}$ ($\sim\varepsilon^2$, §7.7/§7.9), a cota só $\approx\lvert R\rvert^{-1/2}$ (termo linear), então a folga **cresce** com $\lvert R\rvert$. Para diferença de estados $\lVert\cdot\rVert_1\le2$, então a cota é **vácua** em $\lvert R\rvert=16$ ($2{,}70$ e $3{,}29$) e pouco informativa em $\lvert R\rvert=64$ ($0{,}97$ e $1{,}31$); só em $\lvert R\rvert\gtrsim256$ ela cai para $\approx0{,}5$ ($\lvert L\rvert=2$).

**Limitações.** Só $\lvert L\rvert=2$; erro é cota inferior (40 estados); não testa $\lvert E\rvert$ grande nem $\omega$ não-hermitiana; sem comparação com a cota $O(\sqrt\varepsilon)$ (que não está provada).

### 7.18 Conferência de `approx_recovery_cptp_trace` e teste da hipótese $\mathcal N(\mathbb 1)\le\tau\mathbb 1$ (`cptp_completion_check`)

`MODEL`. $\lvert L\rvert=2$, Haar, $N=6$ realizações × 40 estados puros, semente 2026 e 1; $c=1/\lambda_{\max}(Q)$ (maior $c$ com $\Delta\succeq0$; `ok=True` em **todas** as realizações; gerada por `cptp_completion_table((2,4),(16,64,256,1024),6,40,2026)`, um único `default_rng(2026)` compartilhado). Erro $=\max_\rho\lVert\mathcal R\mathcal N(\rho)-\rho\rVert_1$ (cota inferior do pior caso); média ± desvio-padrão amostral.

| $\lvert E\rvert$ | $\lvert R\rvert$ | $\lambda_{\max}(Q)/\tau$ | $c\tau$ | erro (traço) | cota provada (média; **vácua** se $>2$) |
|---|---|---|---|---|---|
| 2 | 16 | $1{,}50$ | $0{,}67$ | $0{,}63\pm0{,}08$ | $5{,}5$ (vácua) |
| 2 | 64 | $1{,}30$ | $0{,}77$ | $0{,}44\pm0{,}07$ | $2{,}6$ (vácua) |
| 2 | 256 | $1{,}15$ | $0{,}87$ | $0{,}25\pm0{,}04$ | $1{,}5$ |
| 2 | 1024 | $1{,}07$ | $0{,}94$ | $0{,}12\pm0{,}02$ | $0{,}6$ |
| 4 | 16 | $2{,}21$ | $0{,}46$ | $0{,}99\pm0{,}10$ | $6{,}0$ (vácua) |
| 4 | 64 | $1{,}55$ | $0{,}64$ | $0{,}67\pm0{,}02$ | $3{,}3$ (vácua) |
| 4 | 256 | $1{,}26$ | $0{,}79$ | $0{,}39\pm0{,}02$ | $1{,}7$ |
| 4 | 1024 | $1{,}15$ | $0{,}87$ | $0{,}25\pm0{,}04$ | $1{,}0$ |

$[[5,1,3]]$ com 1 qubit no ambiente: $\lambda_{\max}/\tau=1$ exato, erro $\sim10^{-15}$, cota $0$ (recuperação exata, $\mathcal R$ coincide com o dual TP).

**Leitura.** (i) A cota **vale** em todos os casos. (ii) **Resultado negativo importante:** a hipótese do dual "natural" $c=\tau^{-1}$ ($\lambda_{\max}(Q)\le\tau$) **falha em Haar** em todos os tamanhos testados ($\lambda_{\max}/\tau>1$), decaindo só lentamente a $1$. (iii) O erro de recuperação por canal cai com $\lvert R\rvert$ ($\approx\lvert R\rvert^{-1/2}$ para $\lvert E\rvert=2$; para $\lvert E\rvert=4$ a queda é ainda mais lenta, razões $\approx0{,}6$–$0{,}7$ a cada $\times4$ em $\lvert R\rvert$), **bem mais devagar** que o do dual CP puro (§7.17, $\approx\lvert R\rvert^{-1}$) — o preço de impor trace-preserving por este completamento. Para recuperação por canal com boa taxa, o caminho continua sendo Petz (§6.8), cuja versão aproximada não está provada.

**Limitações.** Só $\lvert L\rvert=2$; erro é cota inferior (40 estados); um único $u$; nenhuma comparação formal com Petz aproximado; a hipótese $\mathbb 1-cQ\succeq0$ **não** foi derivada de ε-cegueira.

### 7.19 Escala de $\varepsilon_1$ (traço) em Haar com $\lvert E\rvert$ crescente (`trace_scaling_table`, hipótese H6)

`MODEL`. **Critério fixado antes de rodar** (docs/VALIDACAO.md, H6): $\varepsilon_1$ deve cair como $\lvert R\rvert^{-1/2}$ (inclinação log–log em $[-0{,}65,-0{,}35]$); **refutada** se a inclinação for $>-0{,}25$. $\lvert L\rvert=2$, Haar, $N=6$ realizações × 60 estados puros $\rho=\lvert\psi\rangle\!\langle\psi\rvert-\lvert\phi\rangle\!\langle\phi\rvert$, semente 2026 (um único `default_rng`, ordem dos laços), média ± desvio-padrão amostral ($\mathrm{ddof}=1$). **$\varepsilon_1$ é limite inferior** (amostragem).

| $\lvert E\rvert$ | $\lvert R\rvert$ | $\varepsilon_{\rm HS}$ | $\varepsilon_1\ (\ge)$ | $\varepsilon_1/\varepsilon_{\rm HS}$ |
|---|---|---|---|---|
| 2 | 16 | $0{,}308\pm0{,}039$ | $0{,}302\pm0{,}038$ | $0{,}98$ |
| 2 | 64 | $0{,}134\pm0{,}037$ | $0{,}132\pm0{,}036$ | $0{,}98$ |
| 2 | 256 | $0{,}084\pm0{,}014$ | $0{,}083\pm0{,}015$ | $0{,}99$ |
| 4 | 16 | $0{,}294\pm0{,}026$ | $0{,}362\pm0{,}031$ | $1{,}23$ |
| 4 | 64 | $0{,}146\pm0{,}020$ | $0{,}182\pm0{,}015$ | $1{,}25$ |
| 4 | 256 | $0{,}076\pm0{,}010$ | $0{,}092\pm0{,}012$ | $1{,}21$ |
| 8 | 16 | $0{,}272\pm0{,}027$ | $0{,}444\pm0{,}031$ | $1{,}63$ |
| 8 | 64 | $0{,}141\pm0{,}012$ | $0{,}236\pm0{,}021$ | $1{,}67$ |
| 8 | 256 | $0{,}068\pm0{,}006$ | $0{,}115\pm0{,}008$ | $1{,}70$ |
| 16 | 64 | $0{,}136\pm0{,}004$ | $0{,}322\pm0{,}016$ | $2{,}36$ |
| 16 | 256 | $0{,}065\pm0{,}002$ | $0{,}156\pm0{,}005$ | $2{,}38$ |

($\lvert E\rvert=16$: $N=4$ realizações, 40 estados, mesma semente; só dois valores de $\lvert R\rvert$, inclinação de $\varepsilon_1$ $=-0{,}53$.)

Inclinações log–log (3 pontos, $\lvert R\rvert=16,64,256$): $\varepsilon_{\rm HS}$: $-0{,}47$; $-0{,}49$; $-0{,}50$; $\varepsilon_1$: $-0{,}47$ ($\lvert E\rvert=2$), $-0{,}49$ (4), $-0{,}49$ (8) para $\lvert E\rvert=2,4,8$.

**Resultado.** **H6 não foi refutada** para $\lvert E\rvert\le16$: $\varepsilon_1\sim\lvert R\rvert^{-1/2}$ (inclinações $\approx-0{,}47$ a $-0{,}49$, dentro do critério). **Novo:** a razão $\varepsilon_1/\varepsilon_{\rm HS}$ **cresce com $\lvert E\rvert$** ($\approx1{,}0;\ 1{,}2;\ 1{,}7;\ 2{,}4$ para $\lvert E\rvert=2,4,8,16$) e é estável em $\lvert R\rvert$ — e fica **perto do máximo** permitido. O teto certo é $\sqrt{\lvert E\rvert/2}$ ($1;\ 1{,}4;\ 2;\ 2{,}8$), não $\sqrt{\lvert E\rvert}$, porque a entrada tem traço nulo e $\lVert\rho\rVert_F=\lVert\rho\rVert_1/\sqrt2$. A razão chega a $\approx84$–$100\%$ dele: a conversão $\lVert\cdot\rVert_1\le\sqrt d\lVert\cdot\rVert_F$ é **quase saturada** em Haar (observação; no código da §7.15 ela é saturada).

**Limitações.** 3 valores de $\lvert R\rvert$ ($16$–$256$) e inclinação por ajuste de 3 pontos (incerteza grande, sem erro padrão da inclinação); $\varepsilon_1$ é **cota inferior** — a conclusão "cai como $\lvert R\rvert^{-1/2}$" vale para o **limite inferior**, o supremo verdadeiro pode cair mais devagar; só $\lvert L\rvert=2$; $\lvert E\rvert=16$ com só 2 pontos e $N=4$.

### 7.20 $\delta/\varepsilon^2$ com $\lvert E\rvert>2$ e $\lvert L\rvert>4$ (`delta_over_eps2_table`, $N=30$)

`MODEL`. Hipótese (VALIDACAO H2): a média de $\delta/\varepsilon^2$ (termo linear de DR6 dividido por $\varepsilon^2$, a escala do termo quadrático) fica $<0{,}5$. Critério fixado antes: refutada se alguma média $\ge0{,}5$. Haar, semente 2026, $N=30$, média ± desvio-padrão amostral ($\mathrm{ddof}=1$).

| $\lvert E\rvert$ | $\lvert L\rvert$ | $\lvert R\rvert=32$ | $\lvert R\rvert=128$ |
|---|---|---|---|
| 2 | 2 | $0{,}29\pm0{,}21$ | $0{,}27\pm0{,}17$ |
| 2 | 4 | $0{,}13\pm0{,}06$ | $0{,}12\pm0{,}05$ |
| 2 | 8 | $0{,}05\pm0{,}02$ | $0{,}06\pm0{,}03$ |
| 4 | 2 | $0{,}15\pm0{,}08$ | $0{,}22\pm0{,}08$ |
| 4 | 4 | $0{,}14\pm0{,}04$ | $0{,}14\pm0{,}04$ |
| 4 | 8 | $0{,}07\pm0{,}01$ | $0{,}08\pm0{,}02$ |
| 8 | 2 | $0{,}12\pm0{,}04$ | $0{,}10\pm0{,}05$ |
| 8 | 4 | $0{,}12\pm0{,}02$ | $0{,}12\pm0{,}03$ |
| 8 | 8 | $0{,}10\pm0{,}01$ | $0{,}09\pm0{,}01$ |

**Resultado.** Máximo das médias $=0{,}29$ ($\lvert E\rvert=\lvert L\rvert=2$): H2 **não refutada** nesta faixa. A razão **não** cresce com $\lvert E\rvert$ nem com $\lvert L\rvert$ (decresce com $\lvert L\rvert$ para $\lvert E\rvert$ pequeno); o desvio é grande para $\lvert L\rvert=2$ (coeficiente de variação $\approx0{,}7$), então valores individuais podem passar de $0{,}5$.

**Limitações.** Média, não máximo: realizações isoladas excedem a média; $\lvert L\rvert\le8$, $\lvert E\rvert\le8$; só Haar. Observação numérica — não é cota.

### 7.21 Norma em traço nulo para $\lvert E\rvert=7,8,9$ (extensão da §7.12, conjectura $\sqrt{\lfloor\lvert E\rvert^2/2\rfloor/\lvert E\rvert}$)

`MODEL`. Mesma busca da §7.12 (L-BFGS, $\lvert R'\rvert=\lvert E'\rvert=\lvert E\rvert$, 4 reinícios, semente 2026), agora fora da faixa em que a fórmula foi ajustada ($\lvert E\rvert\le6$). **Critério fixado antes de rodar:** a conjectura é **refutada** se o máximo encontrado **exceder** a fórmula (um valor acima dela é um contraexemplo, pois o máximo numérico é cota inferior do supremo); um valor abaixo é inconclusivo (otimização local pode falhar).

| $\lvert E\rvert$ | máx. encontrado | fórmula | diferença | dp entre reinícios |
|---|---|---|---|---|
| 7 | $1{,}85164$ | $1{,}85164$ | $-6\times10^{-7}$ | $1{,}4\times10^{-6}$ |
| 8 | $1{,}99999$ | $2{,}00000$ | $-3\times10^{-6}$ | $0{,}029$ |
| 9 | $2{,}10695$ | $2{,}10819$ | $-1{,}2\times10^{-3}$ | $0{,}034$ |

**Resultado.** Nenhum valor excede a fórmula: **conjectura não refutada** até $\lvert E\rvert=9$. Para $\lvert E\rvert=7,8$ há coincidência a $\sim10^{-6}$. Para $\lvert E\rvert=9$ o ótimo ficou $1{,}2\times10^{-3}$ **abaixo**, e o desvio entre reinícios é grande ($0{,}03$ para $\lvert E\rvert=8,9$: parte dos reinícios parou em ótimos locais piores); portanto $\lvert E\rvert=9$ é **consistente, mas não confirma** a igualdade — pode ser falha de otimização (4 reinícios, 500 iterações) ou a fórmula pode não valer exatamente.

**Repetição para $\lvert E\rvert=9$ (12 reinícios, semente 2031):** máximo $2{,}10728$ contra a fórmula $2{,}10819$ (diferença $-9\times10^{-4}$; desvio entre reinícios $0{,}031$). Com o triplo de reinícios a lacuna encolheu só de $1{,}2\times10^{-3}$ para $9\times10^{-4}$ e **continua abaixo** da fórmula; nenhum reinício a excede. Isto **não** distingue "fórmula exata e otimizador preso em ótimos locais" de "supremo ligeiramente menor que a fórmula em $\lvert E\rvert=9$ (ímpar)". Resolver exigiria um otimizador melhor ou uma construção explícita de $U$.

**Limitações.** Cota inferior por otimização local; 4 reinícios (12 na repetição de $\lvert E\rvert=9$); sem prova de que o supremo é atingido por algum $U$ — a conjectura continua **não provada** em Lean e a cota de `approxBlind_step` segue $\min(\lvert E\rvert,\sqrt{\lvert R'\rvert})$.

### 7.22 Hayden–Preskill como código: Haar contra Clifford em norma de traço (`hp_clifford_vs_haar_table`, hipótese H7)

`MODEL`. O protocolo de Hayden–Preskill (`experiments/hayden_preskill`) vira um código quântico: $V:\mathbb C^{2^k}\to(D\otimes R_e)\otimes Z$, $V\lvert m\rangle=(U\otimes\mathbb 1_{R_e})(\lvert m\rangle\otimes\lvert\Phi\rangle_{B R_e})$, com $\lvert R\rvert=2^{d+n_B}$ (radiação coletada $D$ + antiga $R_e$), $\lvert E\rvert=2^{k+n_B-d}$ ($Z$, o resto do buraco negro) e $\lvert L\rvert=2^k$. $V$ é isometria (conferido). $U$ Haar ou circuito Clifford (H, S, CNOT, profundidade $10n^2$, **não** uniforme no grupo de Clifford). $k=1$, $n_B=3$.

**Honestidade sobre a ordem.** Uma rodada exploratória ($N=20$, semente 2026) mostrou o padrão; **a hipótese abaixo foi fixada depois dela** e confirmada numa rodada **nova** ($N=40$, semente 2027, 40 estados + 3 eixos de Pauli por amostra). A confirmação é independente da exploração, mas a hipótese não é prévia.

**H7 (critério).** Para $d=1,2,3$: (i) em Haar, $\varepsilon_1$ é concentrado (desvio $<0{,}1$) e **nenhuma** amostra tem $\varepsilon_1<0{,}05$; (ii) em Clifford, $\varepsilon_1$ é **bimodal** em $\{0,1\}$: a fração com $\varepsilon_1<0{,}05$ está estritamente entre $0$ e $1$ e o desvio é $>0{,}2$. **Refutada** se Clifford tiver desvio $\le$ ao de Haar ou nenhuma amostra perto de $0$.

| $d$ | $\lvert E\rvert$ | Haar $\varepsilon_{\rm HS}$ | Haar $\varepsilon_1$ ($\ge$) | Clifford $\varepsilon_{\rm HS}$ | Clifford $\varepsilon_1$ ($\ge$) | frac. Clifford com $\varepsilon_1<0{,}05$ |
|---|---|---|---|---|---|---|
| 1 | 8 | $0{,}276\pm0{,}013$ | $0{,}491\pm0{,}030$ | $0{,}375\pm0{,}219$ | $0{,}75\pm0{,}44$ | $0{,}25$ |
| 2 | 4 | $0{,}204\pm0{,}027$ | $0{,}256\pm0{,}040$ | $0{,}177\pm0{,}310$ | $0{,}25\pm0{,}44$ | $0{,}75$ |
| 3 | 2 | $0{,}159\pm0{,}046$ | $0{,}156\pm0{,}046$ | $0{,}050\pm0{,}221$ | $0{,}05\pm0{,}22$ | $0{,}95$ |

$N=40$, média ± desvio-padrão amostral ($\mathrm{ddof}=1$); $d=0$ ($\varepsilon_1=1$) e $d=4$ ($\lvert E\rvert=1$, $\varepsilon_1=0$) são os extremos triviais e coincidem. Em Haar nenhuma amostra tem $\varepsilon_1<0{,}05$. Numa repetição de conferência em $d=2$ (40 circuitos Clifford, fluxo de sorteios distinto da tabela, semente 2027), **todos** os valores de $\varepsilon_1$, arredondados a 2 casas, foram $0$ (35) ou $1$ (5); a fração de zeros ($0{,}875$) difere da tabela ($0{,}75$) por flutuação amostral ($\mathrm{EP}\approx0{,}07$).

**Resultado.** H7 **não refutada**. Em Clifford, $\varepsilon_1\in\{0,1\}$ (no conjunto amostrado): ou o código é cego a $E$ (decodificação perfeita) ou $E$ lê um observável lógico de Pauli por inteiro. A **média** de Clifford ($0{,}25$ em $d=2$) é próxima da de Haar, mas descreve uma mistura de $75\%$ de códigos perfeitos e $25\%$ em que ao menos um Pauli lógico vaza por inteiro — a média esconde o pior caso. Isto reproduz em norma de traço a distinção estabilizador/Haar que a informação mútua do `experiments/hayden_preskill` não separa.

**Explicação (hipótese, não provada aqui).** Para um código estabilizador, o canal complementar de um Pauli lógico é ou nulo ou um Pauli de $E$ de norma unitária; não há "vazamento parcial". É uma conjectura de mecanismo, não verificada em Lean nem derivada neste texto.

**Limitações.** $\varepsilon_1$ é cota inferior (amostragem + 3 Pauli); $k=1$, $n_B=3$ apenas; circuito Clifford não uniforme; não prova nada sobre buracos negros reais.

### 7.23 Profundidade do circuito Clifford em Hayden–Preskill (`hp_depth_table`, hipótese H8)

`MODEL`. Mesmo código da §7.22 ($k=1$, $n_B=3$, $d=2$, $\lvert E\rvert=4$), com circuito Clifford de $\text{depth}$ portas aleatórias (H, S, CNOT); $\text{depth}=0$ é $U=\mathbb 1$ (o diário já está nos qubits de $D$).

**H8 (critério, fixado depois de uma rodada exploratória de $N=60$, semente 2028, e testado numa rodada nova $N=100$, semente 2029, 20 estados + 3 eixos de Pauli):** (i) $\varepsilon_1\in\{0,1\}$ em **toda** profundidade; (ii) a fração $f_0$ de circuitos com $\varepsilon_1<0{,}05$ é $\ge0{,}9$ para $\text{depth}\le8$ e estabiliza num patamar em $[0{,}7;0{,}9]$ para $\text{depth}\ge32$. **Refutada** se algum valor cair em $(0{,}05;0{,}95)$ ou se $f_0$ ficar fora dessas faixas.

| depth | $\varepsilon_1$ média | desvio ($\mathrm{ddof}=1$) | $f_0$ | frac. em $\{0,1\}$ |
|---|---|---|---|---|
| 0 | $0{,}00$ | $0{,}00$ | $1{,}00$ | $1{,}00$ |
| 8 | $0{,}04$ | $0{,}20$ | $0{,}96$ | $1{,}00$ |
| 32 | $0{,}13$ | $0{,}34$ | $0{,}87$ | $1{,}00$ |
| 64 | $0{,}12$ | $0{,}33$ | $0{,}88$ | $1{,}00$ |
| 160 | $0{,}19$ | $0{,}39$ | $0{,}81$ | $1{,}00$ |
| 400 | $0{,}10$ | $0{,}30$ | $0{,}90$ | $1{,}00$ |

$N=100$; erro-padrão binomial de $f_0\approx0{,}03$–$0{,}04$.

**Resultado.** H8 **não refutada**: a bimodalidade vale em toda profundidade (inclusive nas profundidades baixas), e $f_0$ cai de $1$ para um patamar $\approx0{,}8$–$0{,}9$ a partir de $\approx32$ portas ($\approx2n^2$ com $n=4$). A diferença entre patamares ($0{,}81$ vs $0{,}90$) e contra os $0{,}75$ da §7.22 está no nível de $1$–$2$ erros-padrão; **não** afirmo valor assintótico, só o intervalo.

**Leitura.** Não há tempo de scrambling visível nesta escala: $f_0$ não oscila nem cruza uma transição nítida; com $n=4$ qubits o patamar chega em dezenas de portas. Para ver uma transição de fase de recuperação é preciso $n$ maior (custo $4^n$ no simulador atual).

**Limitações.** $n=4$ qubits; um $d$; $\varepsilon_1$ é cota inferior (mas em $\{0,1\}$ a cota amostrada com Paulis é suficiente nos casos vistos: um valor $0$ significaria o supremo não detectado pelos Paulis amostrados — **não** provado que é $0$ exato); circuito não uniforme.

### 7.24 Hayden–Preskill com estabilizadores: contagem exata, independência de $n_B$ e tempo de scrambling (`stabilizer_hp.py`, hipóteses H9–H11)

**Camada.** Aqui há **dedução** (§7.24.1, no papel, não em Lean) e **numérico exato em $\mathbb F_2$** (§7.24.2); as hipóteses H9–H11 são observações numéricas.

**7.24.1 Critério algébrico (dedução, papel).** Código $V\lvert m\rangle=(U\otimes\mathbb 1_{R_e})(\lvert m\rangle\otimes\lvert\Phi\rangle_{BR_e})$ (§7.22), $U$ Clifford. Para $O$ operador em $E=Z$:
$$V^\dagger(\mathbb 1_R\otimes O)V=\langle\Phi\rvert\,(U^\dagger O U)\,\lvert\Phi\rangle_{B R_e}\ \overset{\text{se }U^\dagger OU=Q_L\otimes Q_B}{=}\ \tfrac{\operatorname{Tr}Q_B}{\lvert B\rvert}\,Q_L .$$
Para $O$ Pauli, $U^\dagger OU$ é um Pauli (a menos de fase) $Q_L\otimes Q_B$, e $\operatorname{Tr}Q_B\neq0\iff Q_B=\mathbb 1$. Logo (Knill–Laflamme, §6) o código é **cego a $E$** ($\varepsilon=0$) se e somente se **nenhum** Pauli lógico não trivial $P\otimes\mathbb 1_B$ tem imagem $U(P\otimes\mathbb 1_B)U^\dagger$ com suporte só em $Z$; senão há $O$ em $Z$ com $V^\dagger OV\propto P\neq\mathbb 1$ e $E$ lê o observável lógico $P$ por inteiro ($\varepsilon_1=1$). Daí $\varepsilon_1\in\{0,1\}$ (confirma a bimodalidade da §7.22 como **consequência**, não só observação — para Pauli lógicos; a passagem de "algum Pauli vaza" a $\varepsilon_1=1$ usa que Pauli de $Z$ distingue autoestados de $P$: o canal complementar restrito a $P$ preserva seus autovalores $\pm1$, de norma de traço 1).

*Limite desta dedução:* assume $U$ Clifford exato, $\lvert\Phi\rangle$ de Bell e entrada $\mathbb 1/\lvert L\rvert$; não há versão em Lean.

**7.24.2 Simulação exata em $\mathbb F_2^{2n}$.** Pela dedução, basta rastrear as $2k$ imagens dos geradores lógicos ($H$: troca $x_q\leftrightarrow z_q$; $S$: $z_q\mathrel{\oplus}=x_q$; CNOT$(c\to t)$: $x_t\mathrel{\oplus}=x_c$, $z_c\mathrel{\oplus}=z_t$) e testar os $4^k-1$ produtos não triviais. Custo $O(\text{depth}\cdot k)$ por circuito (sem $4^n$). **Teste T (bug):** com o mesmo gerador de números aleatórios, o resultado coincide com $\varepsilon_1$ da simulação por unitária em $120/120$ circuitos ($n=4$, $d=1,2$, profundidades $30$ e $120$; todos com $\varepsilon_1\in\{0,1\}$).

**Contagem exata ($k=1$, $U$ uniforme).** O grupo simplético age transitivamente nos pares $(a,b)$ com $\omega(a,b)=1$; logo $(UX_0U^\dagger,UZ_0U^\dagger)$ é um par simplético uniforme. Vazamento $\iff a\in W$ ou $b\in W$ ou $a+b\in W$, com $W=\{$Pauli com identidade em $D\}$, $\lvert W\setminus0\rvert=4^{n-d}-1$. Por enumeração ($n\le6$):

| $n$ | $d=2$ exato | cota da união $3(4^{n-d}-1)/(4^n-1)$ |
|---|---|---|
| 3 | $0{,}1369$ | $0{,}1429$ |
| 4 | $0{,}1691\ (=23/136)$ | $0{,}1765$ |
| 5 | $0{,}1771$ | $0{,}1848$ |
| 6 | $0{,}1790$ | — |

(o mesmo código dá, para $n=4$: $d=1$: $0{,}6176$; $d=3$: $0{,}0349$.) A fração $\approx0{,}17$ da §7.22/§7.23 ($f_0\approx0{,}8$–$0{,}9$) **é** esta contagem: a oscilação entre $0{,}75$ e $0{,}90$ vista antes era ruído amostral de $N\le100$ ($\mathrm{EP}\approx0{,}035$–$0{,}07$).

**H9 (critério fixado antes de rodar).** Com $k=1$, $d=2$: o vazamento de circuitos profundos ($40\,n\ln n$ portas) fica dentro de $3$ erros-padrão da contagem exata em $n=4$ e em $[0{,}16;0{,}20]$ para $n_B$ de $3$ a $48$ (independência de $n_B$). Resultado ($S=3000$): $0{,}171$ ($n_B=3$; exato $0{,}169$), $0{,}185$ (6), $0{,}178$ (12), $0{,}173$ (24), $0{,}177$ (48), EP $\approx0{,}007$. **Não refutada.** Tradução física: a **taxa de erro de Hayden–Preskill em estabilizadores decai como $\approx3\cdot4^{-d}$, sem depender do tamanho do buraco negro**, o análogo discreto de "recupera-se o diário após $d\gtrsim k+c$ qubits".

**H11 (critério: patamar $\le$ cota da união $(4^k-1)(4^{n-d}-1)/(4^n-1)$ a $3\sigma$).** $n_B=12$, $S=3000$, circuito profundo: $k=1$: $d=2,3,4\to0{,}176;\ 0{,}041;\ 0{,}010$ (cota $0{,}188;\ 0{,}047;\ 0{,}012$); $k=2$: $d=3,4,5\to0{,}224;\ 0{,}057;\ 0{,}017$ (cota $0{,}234;\ 0{,}059;\ 0{,}015$); $k=3$: $d=4,5,6\to0{,}227;\ 0{,}055;\ 0{,}012$ (cota $0{,}246;\ 0{,}062;\ 0{,}015$). **Não refutada**; a cota da união é **justa a $\sim5$–$20\%$** para $d\ge k+1$ e frouxa para $d$ pequeno (em $k=1$, $d=1$: exato $0{,}62$ contra cota $0{,}74$).

**H10 (critério fixado antes de rodar).** $t^*(n)$ := primeira profundidade em que $P(\text{vazar})\ge\tfrac12\cdot$patamar; $k=1$, $d=2$; a inclinação log–log de $t^*$ contra $n=k+n_B$ deve estar em $[0{,}8;1{,}5]$. Resultado ($S=1500$, $n_B=4,8,16,32,64$; patamar $0{,}176$–$0{,}180$ em todos): $t^*=17,37,86,178,463$; inclinação $1{,}27$. **Não refutada**; $t^*/n$ cresce lentamente ($3{,}4\to7{,}1$), compatível com $n\ln n$ (embaralhamento de todos-com-todos), mas **não distingo** $n\ln n$ de $n^{1{,}3}$ com 5 pontos. Há ainda um possível excesso transitório acima do patamar (pico $\approx0{,}21$ em $n_B=16,32$, a $\sim3\sigma$): **não testado**. Figura 8.

![Figura 8](figuras/fig8_stabilizer_hp.png)

**Figura 8** (`docs/figuras/fig8_stabilizer_hp.png`). (a) $P(\varepsilon_1=1)$ vs profundidade, $n_B=4\ldots64$; (b) patamar vs $d$ com a cota da união (tracejado, guia); (c) $t^*$ vs $n$ (guias pontilhado/tracejado sem ajuste). Barras = erro-padrão binomial, $S$ declarado. Figura não é prova.

**Limitações.** Portas **todos-com-todos** (sem localidade): o tempo de scrambling de dinâmica local seria $\propto n$ ou pior, não $n\ln n$. Só estabilizadores; $\varepsilon_1\in\{0,1\}$ **não** vale para $U$ de Haar (§7.22). Vazamento em Pauli não prova nada sobre decodificação eficiente. A dedução §7.24.1 não está em Lean.

### 7.25 Decodificação explícita (Petz) em Hayden–Preskill: classificação exata em Clifford e lei $2^{2d-2k}$ em Haar (`hp_petz_infidelity`, hipóteses H12–H14)

`MODEL`. Mede-se agora o erro de **decodificação**, não só a cegueira: $1-F_e(\mathcal R_{\rm Petz}\circ\mathcal N)$ com entrada maximamente emaranhada (`entanglement_fidelity` com `petz_kraus`, §6). $k=1$; código do §7.22.

**7.25.1 Classificação exata em Clifford.** Seja $m=\dim_{\mathbb F_2}$ do subgrupo de Paulis lógicos cuja imagem tem suporte só em $Z$ (`leak_dim`; $m\in\{0,1,2\}$, $2^m-1\in\{0,1,3\}$ Paulis vazando).

> **Fórmula (verificada numericamente, derivação só como esboço).** $1-F_e(\mathcal R_{\rm Petz}\circ\mathcal N)=1-2^{-m}$, isto é, $\{0,\ \tfrac12,\ \tfrac34\}$.

*Esboço da razão.* $m=0$: código cego, Petz recupera exatamente (Teorema 1). $m=1$: $E$ lê um Pauli lógico $P$ inteiro, então o canal efetivo apaga a coerência entre autoestados de $P$ (desfasamento completo), de fidelidade de emaranhamento $\tfrac12$. $m=2$: os três Paulis vazam, a informação clássica e quântica vai toda para $E$, $F_e=\tfrac14=1/\lvert L\rvert^2$. **Não demonstrado** que o Petz atinge exatamente estes valores sem outras correções; a evidência é numérica: **$180/180$** circuitos ($n=4$, $d=1,2,3$, profundidade 200, 60 por $d$) satisfazem $\lvert(1-F_e)-(1-2^{-m})\rvert<10^{-8}$. Ocorrências: $m=0,1,2$ = $(131,44,5)$ (todos os $d$ somados).

**Probabilidades exatas ($k=1$, $U$ uniforme; enumeração em $\mathbb F_2^{2n}$, `uniform_leak_dim_probs_exact`).**

| $n$ | $d$ | $P(m=0)$ | $P(m=1)$ | $P(m=2)$ | erro médio $\tfrac12P_1+\tfrac34P_2$ |
|---|---|---|---|---|---|
| 4 | 1 | $0{,}3824$ | $0{,}5559$ | $0{,}0618$ | $0{,}324$ |
| 4 | 2 | $0{,}8309$ | $0{,}1654$ | $0{,}0037$ | $0{,}0855$ |
| 4 | 3 | $0{,}9651$ | $0{,}0347$ | $0{,}0002$ | $0{,}0175$ |
| 5 | 2 | $0{,}8229$ | $0{,}1732$ | $0{,}0038$ | $0{,}0895$ |

Circuito profundo ($n=4$, $d=2$, 220 portas, $S=2000$): $(0{,}8405;\ 0{,}1545;\ 0{,}0050)$ contra o exato $(0{,}8309;\ 0{,}1654;\ 0{,}0037)$, todos a $\le1{,}4\sigma$.

**7.25.2 Haar.** Três hipóteses, **uma delas refutada**:

- **H12** (critério prévio): a cegueira HS cai $\propto\lvert R\rvert^{-1/2}=2^{-(d+n_B)/2}$ com $n_B$; razão entre $n_B$ consecutivos em $[0{,}55;0{,}9]$. **Confirmada** (todas as razões entre $0{,}61$ e $0{,}68$; assintótico previsto $0{,}71$, e os dados se aproximam por baixo).
- **H13** (critério prévio): a infidelidade de Petz cai $\propto1/\lvert R\rvert$, razão por $n_B$ em $[0{,}3;0{,}7]$. **REFUTADA.** Razão observada $\approx1{,}0$ (a infidelidade **não cai** com $n_B$).
- **H14** (**formulada depois** de ver o resultado de H13; por isso testada em semente nova): a infidelidade de Petz depende de $d$ e **não** de $n_B$ (para $n_B\ge3$): $\lvert\text{razão}(n_B{=}4/n_B{=}3)-1\rvert<0{,}25$. **Não refutada.**

*Por quê (explicação, não provada).* Page/Petz recuperam quando $\lvert R\rvert\gg\lvert E\rvert\lvert L\rvert$. Aqui $\lvert R\rvert=2^{d+n_B}$ e $\lvert E\rvert=2^{k+n_B-d}$, logo $\dfrac{\lvert R\rvert}{\lvert E\rvert\lvert L\rvert}=\dfrac{2^{d+n_B}}{2^{k+n_B-d}\cdot2^k}=2^{2d-2k}$ — **não depende de $n_B$**. Como $\varepsilon_{\rm HS}\sim\lvert R\rvert^{-1/2}$ cai mas $\lvert E\rvert$ cresce, o fator HS→traço (§7.16) é **consistente com** uma compensação: **os dados são compatíveis com o erro de decodificação seguindo $\lvert R\rvert/(\lvert E\rvert\lvert L\rvert)$, e não $\lvert R\rvert$** (não derivado). Isto é a observação central: $\varepsilon_{\rm HS}$ pequeno (que decai com $n_B$) enganaria sobre a recuperação.

| $d$ | $n_B$ | $\varepsilon_{\rm HS}$ | $1-F_e$ | $N$ |
|---|---|---|---|---|
| 1 | 2 | $0{,}415\pm0{,}037$ | $0{,}209\pm0{,}033$ | 30 |
| 1 | 3 | $0{,}276\pm0{,}016$ | $0{,}232\pm0{,}020$ | 30 |
| 1 | 4 | $0{,}186\pm0{,}005$ | $0{,}235\pm0{,}009$ | 30 |
| 2 | 2 | $0{,}324\pm0{,}075$ | $0{,}037\pm0{,}016$ | 30 |
| 2 | 3 | $0{,}212\pm0{,}023$ | $0{,}046\pm0{,}008$ | 30 |
| 2 | 4 | $0{,}140\pm0{,}009$ | $0{,}049\pm0{,}004$ | 30 |
| 3 | 3 | $0{,}166\pm0{,}039$ | $0{,}0098\pm0{,}0042$ | 30 |
| 3 | 4 | $0{,}108\pm0{,}014$ | $0{,}0111\pm0{,}0023$ | 30 |

Semente $4242+d$, média ± desvio-padrão amostral ($\mathrm{ddof}=1$). Razões $n_B=4/3$ da infidelidade: $1{,}015$; $1{,}067$; $1{,}129$. Rodada exploratória anterior (sementes distintas, $N=10$) incluiu $n_B=5$: $d=1$: $0{,}234\pm0{,}004$; $d=2$: $0{,}048\pm0{,}002$ — mesma saturação. Dependência em $d$ ($n_B=4$): $0{,}235;\ 0{,}049;\ 0{,}011$, razões $\approx4{,}8$ e $4{,}4$, compatível com $\approx4^{-d}$.

**7.25.3 Haar contra Clifford.** Em $d=2$ e $n_B$ grande: Haar $1-F_e\approx0{,}048$; Clifford médio $\approx0{,}086$–$0{,}090$ (tabela). Em $d=1$: Haar $\approx0{,}234$, Clifford $\approx0{,}32$. A **média** do erro de decodificação é menor em Haar (fator $\approx1{,}4$–$1{,}9$ aqui), mas a **distribuição** é diferente: Haar sempre erra um pouco, Clifford ou erra $\tfrac12$ ou $\tfrac34$, ou decodifica perfeitamente ($83\%$ em $d=2$). A ordem entre "melhor" e "pior" depende de a figura de mérito ser a média ou o pior caso (resposta aberta ao fim do §7.22).

**Limitações.** $k=1$; $n\le 7$ qubits ($n_B\le5$ só em rodada exploratória); a fórmula $1-2^{-m}$ foi generalizada e derivada condicionalmente na §7.26–§7.28 (verificada para $k=2$); para Clifford, a §7.28 dá uma cota de otimalidade em papel. **Atualização:** fórmula e cota de otimalidade estão em Lean (§6.25–§6.32).

### 7.26 Decodificação em Hayden–Preskill com $k=2$: $1-F_e=1-1/\lvert S\rvert$ (`leak_group_size`, hipóteses H15–H16)

`MODEL`. Generaliza a §7.25 a $k\ge1$. Seja $S$ o subgrupo (módulo fase) dos Paulis lógicos $P\otimes\mathbb 1_B$ cuja imagem $U(P\otimes\mathbb 1_B)U^\dagger$ tem suporte só em $Z$ (§7.24.1), e $\lvert S\rvert=2^m$ (inclui a identidade; $\lvert S\rvert=1$ = cego).

> **Conjectura H15 (formulada antes de rodar; verificada numericamente).** $\;1-F_e(\mathcal R_{\rm Petz}\circ\mathcal N)=1-\dfrac{1}{\lvert S\rvert}.$ Para $k=1$ recupera $\{0,\tfrac12,\tfrac34\}$ (§7.25).

**Resultado.** $200/200$ circuitos Clifford com $k=2$ ($n=5,6$; $d=1,\dots,4$; profundidade 150) satisfazem $\lvert(1-F_e)-(1-1/\lvert S\rvert)\rvert<10^{-8}$, com $\lvert S\rvert=1,2,4,8,16$ ocorrendo $91,50,47,11,1$ vezes (inclusive $\lvert S\rvert=16=l^2$, vazamento total: $1-F_e=\tfrac{15}{16}$, e subgrupos **não abelianos**).

**Esboço de derivação (não rigoroso; superado pela §7.28, que usa o PTM e a dualidade simplética).** Um subgrupo $S$ de Paulis em $k$ qubits (módulo fase) decompõe-se em centro $Z(S)$ (abeliano, $\lvert Z(S)\rvert=2^c$) e parte simplética ($j$ qubits lógicos inteiros em $S$, $\lvert\text{simpl.}\rvert=4^j$), $\lvert S\rvert=2^c4^j$. $E$ mede completamente os geradores do centro (desfasamento, cada um custa fator $\tfrac12$ na fidelidade: projetores conjuntos $2^c$ de posto $l/2^c$, $F_e=2^c(l/2^c)^2/l^2=2^{-c}$) e possui os $j$ qubits lógicos da parte simplética (substituídos por estado fixo, fator $1/l_j^2=4^{-j}$). Petz recupera exatamente o complemento e a fidelidade é o produto $2^{-c}4^{-j}=1/\lvert S\rvert$. **Não demonstrado:** (i) a decomposição centro/simplética como estrutura do canal efetivo; (ii) que o Petz atinge o valor da fatoração (a checagem $200/200$ sustenta, não prova).

**Distribuição de $\lvert S\rvert$ ($k=2$, $n_B=12$, $S=4000$ circuitos Clifford de $30\,n\ln n$ portas).** $\lvert S\rvert$: probabilidade (erro-padrão $\le0{,}008$); último: $\mathbb E[1-1/\lvert S\rvert]$:

| $d$ | $1$ | $2$ | $4$ | $8$ | $\mathbb E[1-F_e]$ |
|---|---|---|---|---|---|
| 2 | $0{,}309$ | $0{,}574$ | $0{,}115$ | $0{,}003$ | $0{,}376$ |
| 3 | $0{,}790$ | $0{,}205$ | $0{,}005$ | — | $0{,}107$ |
| 4 | $0{,}949$ | $0{,}051$ | $0{,}0005$ | — | $0{,}026$ |
| 5 | $0{,}986$ | $0{,}014$ | — | — | $0{,}007$ |

(razões entre $d$ consecutivos $\approx3{,}5$–$4$, compatível com $4^{-d}$ assintótico; **não** ajustado).

**H16 (critério prévio): independência de $n_B$ em Haar com $k=2$** ($\lvert\text{razão}(1-F_e)\ n_B{=}4/3-1\rvert<0{,}25$; $\varepsilon_{\rm HS}$ com razão em $[0{,}55;0{,}9]$). Resultado ($N=16$, semente $6000+d$): $d=2$: $1-F_e=0{,}267;\ 0{,}269;\ 0{,}270$ para $n_B=2,3,4$ (razão $1{,}001$); $\varepsilon_{\rm HS}$ razão $0{,}607$. $d=3$: $0{,}048;\ 0{,}056;\ 0{,}060$ (razão $1{,}063$); $\varepsilon_{\rm HS}$ razão $0{,}560$ (**no limite** da faixa). **Não refutada**: a lei "o erro depende de $d$, não de $n_B$" (H14) vale também para $k=2$.

**Haar contra Clifford ($k=2$, $d=2$, $n_B$ grande).** Haar $1-F_e\approx0{,}27$; Clifford médio $0{,}376$; $d=3$: $0{,}060$ contra $0{,}107$. De novo a média é menor em Haar, mas Clifford tem massa em $\{0,\tfrac12,\tfrac34,\tfrac78,\tfrac{15}{16}\}$.

**Limitações.** $k\le2$; $\lvert S\rvert$ calculado por álgebra em $\mathbb F_2$ só vale para $U$ Clifford exato; a fórmula era conjectura quando esta seção foi escrita e **hoje é teorema em Lean** (§6.25–§6.32); Haar só até $n=6$; razões de $\varepsilon_{\rm HS}$ em $d=3$ encostam no limite do critério.

### 7.27 Síntese: o que a linha Hayden–Preskill (§7.22–7.26) estabelece e o que não

Leia esta seção antes das §7.22–§7.26: ela diz **de que tipo** é cada afirmação. **Atualização:** as afirmações 2 e 2b viraram teoremas em Lean (§6.25–§6.32); as demais seguem no papel ou numéricas.

| # | Afirmação | Tipo | Onde |
|---|---|---|---|
| 1 | Em $U$ Clifford, $E$ aprende algo $\iff$ algum Pauli lógico $P\otimes\mathbb 1_B$ tem imagem só em $Z$; logo $\varepsilon_1\in\{0,1\}$ | dedução no papel (sem Lean) + confirmada em 120/120 circuitos | §7.24.1 |
| 2 | $1-F_e(\mathcal R_{\rm Petz}\circ\mathcal N)=1-1/\lvert S\rvert$, $S$ = subgrupo lógico que vaza | **teorema em Lean** para HP–Clifford ($\sigma\propto\mathbb 1$); antes, conjectura numérica ($k\le2$, 200/200 + 180/180) | §6.27–6.29, §7.25–7.28 |
| 2b | $F_e(\mathcal R\circ\mathcal N)\le1/\lvert S\rvert$ para **toda** recuperação $\mathcal R$ (logo Petz é ótimo, dado 2) | **teorema em Lean** (recuperações TP, `StabIso`) | §6.30, §7.28 |
| 3 | $P(\text{vazar})$ para $U$ uniforme, $k=1$: contagem exata por enumeração em $\mathbb F_2$; para circuito profundo vale a mesma | exato (enumeração, $n\le6$) + numérico | §7.24 |
| 4 | Erro de Hayden–Preskill em estabilizadores $\approx4^{-d}\times$ constante, **independente de $n_B$**; cota da união $(4^k-1)4^{-d}$ justa a 5–20% | numérico ($k\le3$) | §7.24 |
| 5 | Em Haar, $\varepsilon_{\rm HS}\propto2^{-n_B/2}$ mas $1-F_e$ **não** cai com $n_B$ (depende só de $d$) | numérico ($k\le2$, $n\le6$); explicação via $\lvert R\rvert/(\lvert E\rvert\lvert L\rvert)=2^{2d-2k}$ não derivada | §7.25–7.26 |
| 6 | "$1-F_e\propto1/\lvert R\rvert$ em Haar" | **refutada** (H13) | §7.25 |
| 7 | Tempo de scrambling de portas todos-com-todos: $t^*(n)$ com inclinação $\approx1{,}3$ | numérico, 5 pontos, $n\ln n$ e $n^{1,3}$ indistinguíveis | §7.24 |
| 8 | Clifford vs. Haar: médias de erro próximas (Haar um pouco menor), distribuições opostas (Clifford discreta, Haar concentrada) | numérico | §7.22, §7.25–7.26 |

**Lição transversal (a mais robusta).** Cegueira em Hilbert–Schmidt pequena **não** diz que a decodificação é boa: em Haar $\varepsilon_{\rm HS}\to0$ com $n_B$ enquanto o erro de Petz fica constante; o que controla a recuperação é $\lvert R\rvert/(\lvert E\rvert\lvert L\rvert)$, isto é, $d$ (e não o tamanho do buraco negro). Isto é o análogo numérico do resultado §7.16 (cegueira HS $\not\Rightarrow$ cegueira em traço) e do fator $\sqrt d$ HS→traço (§6.16).

**O que continua em aberto aqui.** (i) ~~Provar H17 e formalizar a identidade de $F_e$ e a cota 2b~~ **feito em Lean** (§6.22, §6.27, §6.30); (ii) $k\ge3$ e $n_B>5$ em Haar; (iii) scrambling com portas **locais**; (iv) $F_e$ só vê $\lvert S\rvert$; o PTM distingue $S$ (§7.28), e a classe abeliano/não abeliano é $S\subseteq S^\perp$; (v) qualquer ligação quantitativa com um buraco negro real.

### 7.28 PTM de $\mathrm{Petz}\circ\mathcal N$ em Clifford: projeção sobre o comutante de $S$? (`petz_ptm`, H17, numérica) e cota de otimalidade

`MODEL`. **Matriz de transferência de Pauli** (PTM) de $\Lambda=\mathcal R_{\rm Petz}\circ\mathcal N$: $\Lambda_{ab}=\operatorname{Tr}(P_a^\dagger\Lambda(P_b))/l$ na base de Paulis lógicos $P_a$ ($a\in\mathbb F_2^{2k}$).

> **H17 (formulada antes de rodar).** Para $U$ Clifford, $\ \Lambda_{ab}=\delta_{ab}\,\mathbf 1[P_a\in S^\perp]$: o canal **preserva** cada Pauli lógico que comuta com todos os de $S$ (o subgrupo que vaza para $Z$, §7.24.1) e **anula** os demais. Isto é a projeção ("esperança condicional") sobre a álgebra comutante de $S$.

**Resultado.** $84/84$ circuitos ($k=1,2$; $n_B=3$; $d=1,\dots,k+n_B-1$; 12 por $(k,d)$; profundidade 150), com erro máximo $\max_{ab}\lvert\Lambda_{ab}-\text{previsto}\rvert=1{,}2\times10^{-14}$. **Não refutada.** A primeira versão do teste falhou por **erro meu**: usei $\operatorname{Tr}(P_aP_b)$ com $XZ$ anti-hermitiano (dando $-1$); o correto é $\operatorname{Tr}(P_a^\dagger\,\cdot)$.

**Consequência (derivação condicional de H15).** A fidelidade de emaranhamento de qualquer canal é $F_e=\dfrac1{4^k}\sum_a\Lambda_{aa}$ (média dos autovalores de Pauli; em Lean, `entFid_eq_sum_pauli`, §6.22). Com H17,
$$F_e=\frac{\lvert S^\perp\rvert}{4^k}=\frac1{\lvert S\rvert}\quad\text{(SD3, §6.20)}.$$
Isto **substitui** o esboço centro/simplética da §7.26: não é preciso decompor $S$; basta a dualidade simplética (Lean, §6.20). A conjectura H15 **reduz-se a** H17 + a identidade do PTM + SD3. **Atualização:** as três estão em Lean, logo H15 é teorema para HP–Clifford (§6.27–6.29).

**Por que H17 é plausível (argumento, não prova).** Teoria de correção de álgebras de operadores (Bény–Kempf–Kribs): uma álgebra $\mathcal A$ de observáveis lógicos é recuperável da saída de $\mathcal N$ se e somente se comuta com a imagem lógica das observáveis do ambiente, $V^\dagger(\mathbb 1\otimes O)V$; no caso estabilizador essa imagem é $\operatorname{span}(S)$, e a maior álgebra recuperável é seu comutante, gerado por $S^\perp$. Os Paulis de $S^\perp$ são recuperados e os demais, que não comutam com algum $s\in S$ lido pelo ambiente, são destruídos. **Não provado:** que o mapa de Petz com $\sigma=\mathbb 1/l$ realiza exatamente essa projeção (os dados dizem que sim).

**Metade de H17 vale para QUALQUER recuperação (dedução no papel).** Seja $s\in S$ e $O$ um Pauli em $Z$ com $V^\dagger(\mathbb 1\otimes O)V=s$ (§7.24.1). Como $V$ é isometria e $O$, $s$ são unitários, $\lVert(\mathbb 1\otimes O)V\psi-Vs\psi\rVert^2=2-2\operatorname{Re}\langle\psi\rvert s^\dagger V^\dagger(\mathbb 1\otimes O)V\lvert\psi\rangle=0$, ou seja, $(\mathbb 1\otimes O)V=Vs$: o ambiente **mede $s$ perfeitamente**. Logo $\mathcal N=\mathcal N\circ\Delta_s$ com $\Delta_s(X)=\tfrac12(X+sXs^\dagger)$, e para $P$ que **anticomuta** com algum $s\in S$, $\Delta_s(P)=0$ e, para **toda** recuperação $\mathcal R$, $\Lambda_{PP}=0$ onde $\Lambda=\mathcal R\circ\mathcal N$. Como $\Lambda_{aa}\le1$ ($\lvert\operatorname{Tr}(P^\dagger\Lambda(P))\rvert\le\lVert P\rVert_\infty\lVert\Lambda(P)\rVert_1\le\lVert P\rVert_\infty\lVert P\rVert_1=l$ para canal CPTP), obtém-se a **cota de otimalidade**
$$F_e(\mathcal R\circ\mathcal N)=\frac{1}{4^k}\sum_a\Lambda_{aa}\ \le\ \frac{\lvert S^\perp\rvert}{4^k}=\frac1{\lvert S\rvert}\qquad\text{para toda recuperação }\mathcal R .$$
(**dedução no papel**, usa $F_e=\frac1{4^k}\sum\Lambda_{aa}$ e SD2; **depois formalizada em Lean**, §6.30.) Combinada com H15 ($F_e(\text{Petz})=1/\lvert S\rvert$ numericamente): **Petz atinge o ótimo** nesses códigos — a parte genuinamente numérica de H17 é só "$\Lambda=\mathrm{id}$ em $S^\perp$". Equivalentemente, H17 diz $\mathrm{Petz}\circ\mathcal N=\frac1{\lvert S\rvert}\sum_{s\in S}s(\cdot)s^\dagger$, o *twirl* sobre $S$ (canal de unitárias misturadas, CPTP).

**Resposta à pergunta aberta da §7.26 (abeliano vs. não abeliano).** $F_e$ só vê $\lvert S\rvert$. O PTM carrega mais, mas **distingue qualquer** $S$ de outro (pois $S^{\perp\perp}=S$), inclusive dois abelianos como $\{I,X_1,X_2,X_1X_2\}$ e $\{I,Z_1,Z_2,Z_1Z_2\}$: não separa a classe "abeliano" por si só. O invariante certo é **$S$ abeliano $\iff S\subseteq S^\perp\iff\Lambda$ fixa todo elemento de $S$**; em geral, o centro $Z(S)=S\cap S^\perp$ e $\lvert S\rvert=2^c\,4^j$ com $(c,j)$ determinados por $\dim Z(S)$ e $\lvert S\rvert$. Exemplos ($k=2$): $S=\{I,X_1,Z_1,Y_1\}$ (não abeliano, $c=0,j=1$) tem $S^\perp=\{I,X_2,Y_2,Z_2\}$ (todos os de 4 elementos do qubit 2); $S=\{I,X_1,X_2,X_1X_2\}$ (abeliano, $c=2,j=0$) tem $S^\perp=S$. Em ambos $\lvert S\rvert\cdot\lvert S^\perp\rvert=16=4^k$ (SD2), mas o primeiro **apaga** o qubit 1 e o segundo **desfasa** os dois em $X$.

**Limitações.** $k\le2$, $n\le5$ ($n_B=3$); só circuitos Clifford de profundidade 150 (não uniformes); os dados desta seção são numéricos. **Atualização:** a identidade de $F_e$ (§6.22) e H17 para a família HP–Clifford (§6.27–6.29) estão em Lean; roteiro no papel na §7.50.

---

### 7.29 Códigos aproximados: o ambiente mede $s$ só parcialmente (`env_fidelity_bound_pairs`, H18, numérica)

`MODEL`. Pergunta (“próximo nível” de §7.28): se o ambiente mede o Pauli lógico $s$ só aproximadamente, o que acontece com $\Lambda_{bb}$ (diagonal do PTM de $\mathrm{Petz}\circ\mathcal N$) para $P_b$ que anticomuta com $s$? Perturbei circuitos Clifford ($k=1$, $n_B=3$, $d=2$, $n=4$) por $e^{-i\theta P_a\otimes P_b}$ e por $e^{-i\theta G}$ ($G$ hermitiana aleatória, $\lVert G\rVert=1$), além de Haar.

> **H18 (formulada antes de rodar, critério declarado).** Sejam $\sigma_\pm$ os estados de $E$ quando a entrada é o autoestado $\pm1$ de $P_a$ e $F_a=F(\sigma_+,\sigma_-)=\lVert\sqrt{\sigma_+}\sqrt{\sigma_-}\rVert_1$. Então $\Lambda_{bb}\le F_a$ para todo $P_b$ que anticomuta com $P_a$ (a coerência entre os autoestados de $P_a$ não sobrevive além da fidelidade com que o ambiente os confunde). Refutação: qualquer violação $>10^{-9}$.

**Resultado.** Nenhuma violação. Todos os pares $(a,b)$ anticomutantes: Clifford exato (360 pares), Clifford perturbado com $\theta\le1$ (360), Haar (360), mais $144$ e $720$ pares de duas rodadas anteriores: $\max(\Lambda_{bb}-F_a)\le3\times10^{-15}$. Em Clifford exato a cota **satura** ($\lvert\Lambda-F\rvert<10^{-6}$) em $330/360$ pares; perturbado, folga $\sim10^{-7}$; Haar, folga até $5\times10^{-3}$. Testes: `test_h18_env_fidelity_bound_all_pairs`; validação: `h_env_fidelity_bound`.

**Correção de um erro meu (PR #61).** A primeira versão desta seção dizia “H18 refutada” (violação $1{,}9\times10^{-3}$). Era **bug**: o rótulo $((1),(1))$ é $XZ=-iY$, anti-hermitiano, e `np.linalg.eigh` o tratava como hermitiano (lê só um triângulo), dando autovetores errados e $F_a$ errado. Corrigido (usa-se $iP$ quando $P$ é anti-hermitiano) e **tudo reexecutado**. A rodada exploratória anterior ($\Lambda=\sqrt{1-c^2}$, $20/25$ acertos, e “$\sin2\theta$”) usava o mesmo tipo de cálculo para $c$ em parte dos casos e **não foi reverificada**; fica como observação sem valor probatório, e H18 (que não depende dela) a substitui.

**O que NÃO foi provado.** A cota $\Lambda_{bb}\le F_a$ é numérica ($n=4$, $k=1$, $d=2$): vale em 1080+864 pares, mas não há demonstração. A saturação em Clifford é observada, não explicada (provavelmente: em Clifford $\sigma_\pm$ são ou iguais ou ortogonais, $F\in\{0,1\}$, e $\Lambda\in\{0,1\}$ é a §7.28). Nada sobre $k\ge2$, $n>4$ ou outras perturbações; e “perto de Clifford” não é um modelo de buraco negro.

### 7.30 A cota $\Lambda_{bb}\le F(\sigma_+,\sigma_-)$ vale para **toda** recuperação (dedução no papel; H20, numérica)

`THEOREM` **no papel** (revisada pelo Opus; **não formalizada em Lean**). Esta seção transforma a conjectura H18 (§7.29), observada só para Petz, em cota de informação–perturbação para qualquer recuperação. Notação: $V:\mathbb C^2\to\mathbb C^r\otimes\mathbb C^e$ isometria, $\sigma_\pm=\mathcal N^c(|\pm\rangle\langle\pm|)$ os estados do ambiente para os autoestados $\pm1$ de um Pauli lógico $P_a$, $F(\rho,\sigma)=\lVert\sqrt\rho\sqrt\sigma\rVert_1$, $\mathcal R:\mathbb C^r\to\mathbb C^2$ **qualquer** canal CP (trace-preserving no suporte de $\mathcal N$) e $\Lambda=\mathcal R\circ\mathcal N=\sum_i T_i(\cdot)T_i^\dagger$.

**Lema (purificações).** Se $|\psi\rangle,|\varphi\rangle\in A\otimes B$ purificam $\rho,\sigma$ e $X$ é uma contração em $B$, então $\lvert\langle\psi|(1\otimes X)|\varphi\rangle\rvert\le F(\rho,\sigma)$. *Prova:* em forma matricial $\Psi=\sqrt\rho\,U$, $\Phi=\sqrt\sigma\,W$ (decomposição polar, $U,W$ isometrias parciais); $\langle\psi|1\otimes X|\varphi\rangle=\operatorname{Tr}(U^\dagger\sqrt\rho\sqrt\sigma\,W X^{T})\le\lVert\sqrt\rho\sqrt\sigma\rVert_1\lVert W X^T U^\dagger\rVert_\infty\le F$ (Hölder).

**Teorema (papel).** Para toda $\mathcal R$: $\ \lVert\Lambda(|+\rangle\langle-|)\rVert_1\le F(\sigma_+,\sigma_-)$. Em particular $\lvert D\rvert+\lvert C\rvert\le F$, com $D=\langle+|\Lambda(|+\rangle\langle-|)|-\rangle$ (termo **direto**) e $C=\langle-|\Lambda(|+\rangle\langle-|)|+\rangle$ (termo **cruzado**); e, como $\Lambda_{bb}=\operatorname{Re}D+\operatorname{Re}(\beta^2C)$ para $P_b=\beta|+\rangle\langle-|+\beta^*|-\rangle\langle+|$ anticomutando com $P_a$ ($\lvert\beta\rvert=1$), $\ \Lambda_{bb}\le F(\sigma_+,\sigma_-)$.

*Prova.* (1) Seja $|e_\pm\rangle=\sum_i|i\rangle\otimes T_i|\pm\rangle$ no ambiente total $E'$ (índices de Kraus) $\otimes$ saída ($\mathbb C^2$). Para qualquer $A$ na saída, $\operatorname{Tr}(A\,\Lambda(|+\rangle\langle-|))=\langle e_-|(1\otimes A)|e_+\rangle$. (2) $|e_\pm\rangle$ purificam $\sigma'_\pm=\operatorname{Tr}_{\rm saída}|e_\pm\rangle\langle e_\pm|$. Pelo Lema, $\lvert\operatorname{Tr}(A\Lambda(|+\rangle\langle-|))\rvert\le F(\sigma'_+,\sigma'_-)$ para toda contração $A$; o supremo sobre $A$ é a norma de traço. (3) Com $T_{jk}=M_jK_k$ ($M_j$ Kraus de $\mathcal R$, $K_k$ de $\mathcal N$), $\operatorname{Tr}_j\sigma'_\pm=\sigma_\pm$ porque $\sum_jM_j^\dagger M_j=1$ no suporte; $F$ não diminui sob o traço parcial, logo $F(\sigma'_+,\sigma'_-)\le F(\sigma_+,\sigma_-)$. $\square$

**Revisão do Opus.** Passos (1) e (3) corretos; o passo (2) foi corrigido: o operador que atua não é “projetar a saída em $\langle\pm|$”, e sim uma contração $A$ (p.ex. $|-\rangle\langle+|$) na saída, que faz o papel do purificador. **Correção a um erro meu:** eu esperava que o termo cruzado $C$ **não** fosse limitado por $F$; o Opus mostrou que é (a $|+\rangle\langle-|$ também é contração; e $A_\theta=|-\rangle\langle+|+e^{i\theta}|+\rangle\langle-|$ é unitário, daí $\lvert D\rvert+\lvert C\rvert\le F$). Vale também para $\mathcal R$ só trace-nonincreasing.

**Checagem numérica (H20, formulada antes de rodar; critério: qualquer $\lVert\Lambda(|+\rangle\langle-|)\rVert_1-F>10^{-9}$).** $k=1$, $n=4$, $n_B=3$, $d=2$; Clifford perturbado ($\theta\le1$); recuperações = Petz e isometrias aleatórias $r\to2\otimes m$ com $m$ traçado; $960$ pares×recuperações (semente 4242): $\max(\lVert\cdot\rVert_1-F)=-9\times10^{-8}$; nas rodadas de validação (semente 1618, $960$) idem ($-3{,}7\times10^{-8}$, e $\Lambda_{bb}-F\le-3{,}7\times10^{-8}$). Sem violações; saturação ($<10^{-6}$) só em $6/960$ (recuperações aleatórias são ruins, longe do ótimo). `test_h20_*`, `h_direct_term_any_recovery`.

**Consequência.** Se $P_a$ vaza ($F\ll1$), **todo** Pauli lógico anticomutante tem $\Lambda_{bb}\le F$ em **qualquer** recuperação, não só Petz. É a versão aproximada da cota “$F_e\le1/|S|$” de §7.28 (aí $F=0$ ⇒ $\Lambda_{bb}=0$).

**O que NÃO foi provado.** (i) A prova é de papel (revisada pelo Opus, não verificada por assistente de provas); formalizar em Lean exige fidelidade/Uhlmann, ausentes do Mathlib. (ii) Esta seção trata só $k=1$; a extensão a todo $k$ e estados mistos está provada no papel na §7.56 (H51). (iii) A cota é para um Pauli $b$ isolado; não limita $F_e=\frac1{4^k}\sum_a\Lambda_{aa}$ de forma justa (soma de $F$’s). (iv) Que Petz **sature** a cota (ótimo) em geral: só observado em Clifford exato. (v) Nada sobre buracos negros reais.

### 7.31 Cota para $F_e$ com os três Paulis, e quão perto de ótimo é Petz ($k=1$; `fe_bound_three_paulis`, H21)

`MODEL`/dedução no papel. Com $F_e(\Lambda)=\frac1{4}\sum_{b}\Lambda_{bb}$ ($\Lambda_{00}=1$; em Lean, §6.22) e H20 (§7.30), para **toda** recuperação $\mathcal R$:
$$F_e(\mathcal R\circ\mathcal N)\;\le\;B:=\frac14\Bigl(1+\sum_{b\in\{X,Y,Z\}}\ \min_{a\ \text{anticomuta com}\ b}F_a\Bigr),\qquad F_a=F(\sigma^{(a)}_+,\sigma^{(a)}_-).$$
Cada $\Lambda_{bb}\le F_a$ para os dois $a$ anticomutantes, então vale o mínimo. (É consequência direta de H20: o único ingrediente novo é somar.)

> **H21 (formulada antes de rodar).** $F_e(\mathrm{Petz}\circ\mathcal N)\le B$. Refutação: $F_e-B>10^{-9}$. (Como segue de H20, só a **folga** $B-F_e$ é informativa.)

**Resultado** ($k=1$, $n=4$, $n_B=3$, $d=2$; 80 códigos por família, semente 99; 30 por família no `make validate`): nenhuma violação ($\max(F_e-B)=10^{-15}$). Folga $B-F_e$: Clifford exato $\le5\times10^{-9}$ (**cota saturada**, $B=F_e$); Clifford perturbado ($\theta\le1$) média $0{,}004$, máx $0{,}014$; Haar ($d=2$) média $0{,}019$, máx $0{,}032$. **Correção (§7.32):** estes números de Haar são só para $d=2$; para $d=1$ a folga é $\approx0{,}12$. Teste: `test_h21_*`; validação: `h_fe_bound`.

**Leitura.** Como $B$ limita *toda* recuperação, a folga limita **quão longe do ótimo** Petz está: neste tamanho, no máximo $0{,}032$ em $F_e$ em Haar com $d=2$ (e $\approx0{,}13$ com $d=1$, §7.32). Isto é uma afirmação numérica de $n=4$, $k=1$, não um teorema de quase-otimalidade de Petz.

**O que NÃO foi provado.** (i) A cota depende da prova de papel de H20 (revisada pelo Opus, não formalizada); a identidade $F_e=\frac14\sum\Lambda_{bb}$ está em Lean (§6.22). (ii) Só $k=1$ e $n=4$: não sei como a folga cresce com $n$; em Haar a decodificação de Petz tem $1-F_e\approx$ constante (H14), então a folga pode ficar finita ou não. (iii) A cota ignora relações de complementaridade entre $F_X,F_Y,F_Z$ (o ambiente não distingue bem Paulis anticomutantes ao mesmo tempo); uma cota que as use poderia ser mais justa ou mais forte, **não derivada**.

### 7.32 A folga $B-F_e(\mathrm{Petz})$ em Haar estabiliza em $n_B$ (H22, numérica)

`MODEL`. Pergunta (§7.31): a folga cresce, cai ou fica constante quando $n_B$ aumenta ($k=1$, $d$ fixo, $U$ de Haar)? Raciocínio (inferência, não prova): com $d$ fixo, $|R|/|E|=2^{2d-k}$ não depende de $n_B$, e $1-F_e$ é constante em $n_B$ (H14).

> **H22 (formulada antes de rodar).** A folga fica aproximadamente constante em $n_B$: $\lvert\text{folga}(n_B{=}5)-\text{folga}(n_B{=}3)\rvert<0{,}02$ para $d=1,2$. Refutação: diferença $\ge0{,}02$.

**Resultado** ($N=20$ por ponto, semente 2222, desvio-padrão ddof=1; `fe_gap_nb_table`):

| $d$ | $n_B=2$ | $n_B=3$ | $n_B=4$ | $n_B=5$ |
|---|---|---|---|---|
| 1 | $0{,}095\pm0{,}026$ | $0{,}115\pm0{,}010$ | $0{,}120\pm0{,}005$ | $0{,}124\pm0{,}002$ |
| 2 | $0{,}009\pm0{,}005$ | $0{,}019\pm0{,}005$ | $0{,}022\pm0{,}003$ | $0{,}024\pm0{,}001$ |

Diferenças $\text{folga}(5)-\text{folga}(3)$: $0{,}009$ ($d=1$) e $0{,}005$ ($d=2$); **H22 não foi refutada**. Em todos os 160 códigos $B-F_e>0$ (mínimo $1{,}5\times10^{-3}$). $F_e(\mathrm{Petz})$: $d=1\approx0{,}765$, $d=2\approx0{,}951$ em $n_B=5$.

**Leitura e cuidados.** (i) A folga **ainda sobe devagar** ($d=1$: $+0{,}020,\ +0{,}005,\ +0{,}005$): “estabiliza” é o que o critério $<0{,}02$ diz; não distingue saturação de crescimento lento (por ex. logarítmico). Só $n_B\le5$. (ii) O desvio-padrão cai com $n_B$ (concentração de medida), então o valor típico é bem determinado. (iii) **Folga grande não significa que Petz é ruim:** $B$ é só uma cota superior para toda recuperação, e pode ser frouxa. A folga de $0{,}12$ ($d=1$) deixa em aberto se o ótimo está perto de $B$ ou de Petz. Não calculei a recuperação ótima (um SDP). (iv) A correção de §7.31: “Petz a $\le0{,}032$ do ótimo” vale só para $d=2$.

**O que NÃO foi provado.** Estabilização para $n_B\to\infty$; qualquer relação entre $B$ e a recuperação ótima; $k\ge2$.

### 7.33 A folga $B-F_e(\mathrm{Petz})$ em função de $d$ tem pico em $d=1$ (H23, numérica)

`MODEL`. §7.32 sugeriu que o que importa é $d$ (qubits de Hawking já coletados), não $n_B$. Teste: $k=1$, $n_B=3$, Haar, $d=0,1,2,3$ (com $|R|=2^{d+n_B}$, $|E|=2^{k+n_B-d}$).

> **H23 (formulada antes de rodar).** $d=0$: $|E|>|R|$, $E$ “vê” tudo, $F_a\approx0$, $B\approx F_e\approx\frac14$, folga $\approx0$. $d=3$: $|E|=2$, quase cego, $F_e\approx B\approx1$, folga pequena. A folga **não é monótona**: máxima em $d=1$. Refutação: folga($d{=}0$)$\ge0{,}05$, ou folga($d{=}3$)$\ge0{,}05$, ou folga($d{=}1$) não ser a maior.

**Resultado** ($N=20$ por $d$, semente 3333; `fe_gap_d_table`):

| $d$ | $\lvert R\rvert$ | $\lvert E\rvert$ | $F_e$ (Petz) | $B$ | folga $\pm$ dp |
|---|---|---|---|---|---|
| 0 | 8 | 16 | $0{,}2500$ | $0{,}2500$ | $0{,}0000\pm0{,}0000$ |
| 1 | 16 | 8 | $0{,}7655$ | $0{,}8833$ | $0{,}118\pm0{,}009$ |
| 2 | 32 | 4 | $0{,}9559$ | $0{,}9738$ | $0{,}018\pm0{,}004$ |
| 3 | 64 | 2 | $0{,}9916$ | $0{,}9940$ | $0{,}0024\pm0{,}0008$ |

**H23 não refutada.** Em $d=0$, $F_e=B=\frac14$ (só a identidade lógica passa; a cota é exata e Petz é ótimo). A cota é, portanto, **exata nos dois extremos** ($d=0$ e, em Clifford, §7.31) e frouxa (ou Petz subótimo) no regime intermediário.

**Leitura (inferência, não testada).** O pico em $d=1$ ocorre onde $\lvert R\rvert/\lvert E\rvert=2^{2d-k}$ passa de $<1$ ($d=0$) para $>1$ ($d=2$), isto é, perto da transição em que $R$ e $E$ têm dimensões comparáveis (análogo a Page); com $d=1$ temos $\lvert R\rvert/\lvert E\rvert=2$. Só quatro valores de $d$ e um $n_B$: **não distingue** “pico na transição $\lvert R\rvert\approx\lvert E\rvert$” de “pico em $d=1$ porque sim”. Testar $k=2$ (transição em $d=1,5$) ou outro $n_B$ separaria as duas leituras.

**O que NÃO foi provado.** Que Petz é ou não ótimo em $d=1$ (a folga $0{,}12$ pode ser frouxidão de $B$); nada de $k\ge2$; a localização do pico.

### 7.34 Recuperação ótima por iteração de Reimpell–Werner: Petz é quase ótimo e $B$ é frouxa em $d=1$ (`optimal_recovery_fe`, H24, numérica)

`MODEL`. Pergunta (§7.33): a folga $B-F_e(\mathrm{Petz})\approx0{,}12$ em $d=1$ vem de $B$ frouxa ou de Petz subótimo? Calculei a $F_e$ máxima sobre recuperações CPTP. $F_e=\frac1{l^2}\sum_{ij}\lvert\operatorname{Tr}(R_iK_j)\rvert^2=\sum_i\langle R_i|M|R_i\rangle/l^2$ com $M=\sum_j|K_j^\dagger\rangle\!\rangle\langle\!\langle K_j^\dagger|$, a maximizar com $\sum_iR_i^\dagger R_i=\mathbb 1$. Iteração (Reimpell–Werner): $A_i=MR_i=\sum_j\operatorname{Tr}(R_iK_j)K_j^\dagger$, $R_i\leftarrow A_iQ^{-1/2}$, $Q=\sum_kA_k^\dagger A_k$; cada iterada é CPTP (factível), logo o valor é um **limite inferior** do ótimo.

**Dois erros meus, corrigidos antes de rodar o experimento.** (1) Primeira versão conjugava $c_{ij}=\operatorname{Tr}(R_iK_j)$ no gradiente: a iteração parou **abaixo** de Petz ($0{,}75359<0{,}75367$, impossível para um máximo, já que Petz é factível); isso denunciou o erro. Sem a conjugação: $\ge$ Petz em todos os casos. (2) Inclui Petz como um dos inícios.

> **H24 (formulada antes de rodar).** Em Haar ($k=1$, $n_B=3$, $d=1$): $F_e(\text{ótimo})-F_e(\mathrm{Petz})<0{,}03$, isto é, $B$ é frouxa, não Petz subótimo. Refutação: ótimo$-$Petz $>0{,}06$.

**Resultado** (10 códigos por $d$, semente 8080, $m=l\,r$ Kraus, 4 inícios, 500 iterações):

| $d$ | $F_e$ Petz | $F_e$ ótimo (LB) | $B$ | ótimo$-$Petz | $B-$ótimo |
|---|---|---|---|---|---|
| 1 | $0{,}7782$ | $0{,}7788$ | $0{,}8880$ | $0{,}0006$ (máx $0{,}0012$, mín $4\times10^{-4}$) | $0{,}109$ (mín $0{,}093$) |
| 2 (extra, não declarado) | $0{,}9552$ | $0{,}9552$ | $0{,}9714$ | $\sim10^{-6}$ | $0{,}016$ |

**H24 não refutada.** **Evidência de que é o ótimo global (e não só um máximo local):** em 4 códigos, 5 inícios aleatórios independentes mais o início em Petz convergem ao **mesmo valor até a 5ª casa**. Não é prova: não verifiquei a condição dual de otimalidade (SDP).

**Consequências (numéricas).** (i) $B$ **é frouxa** por $\sim0{,}11$ em $d=1$: a folga de §7.32–§7.33 vem de $B$, não de Petz. (ii) Petz **não é exatamente ótimo** em Haar: ótimo$-$Petz $\ge4\times10^{-4}$ em todos os 10 códigos com $d=1$, embora minúsculo; portanto “Petz extrai tudo o que é possível” (H17/H15) é uma propriedade de **Clifford**, não de Haar. (iii) Um limite justo exigiria uma cota que use a complementaridade entre $F_X,F_Y,F_Z$ (não derivada).

**O que NÃO foi provado.** Otimalidade global (ver acima); nada de $k\ge2$, $n_B\ne3$; que a diferença ótimo$-$Petz seja $O(10^{-3})$ em geral (só $n=4$, $d=1,2$).

### 7.35 H25 refutada (comutador) e fórmula espectral da fidelidade do ambiente (H26) — `env_states_pm`, `env_fidelity_spectral`

`MODEL` + dedução no papel. **O que perguntei (§7.34):** o que controla a distância ótimo$-$Petz ($\approx6\times10^{-4}$ em Haar, $0$ em Clifford)? Sugeri a não-comutatividade $c=\max_a\lVert[\sigma^{(a)}_+,\sigma^{(a)}_-]\rVert_F$ e previ $\text{ótimo}-\text{Petz}\propto c^2$ (**H25**, refutação: inclinação log–log fora de $[1{,}5;2{,}5]$).

**Resultado: H25 refutada, e de forma degenerada.** Em 60 códigos (Clifford perturbado, $\theta\in[0{,}02;1]$, $d=1$, semente 6060) $c=3\times10^{-17}$ **em todos**, enquanto ótimo$-$Petz chegou a $2{,}3\times10^{-3}$: gap positivo com $c=0$. Em Haar, idem ($c\sim10^{-17}$ com $\lVert\sigma\rVert\approx0{,}39$). A variável que propus era **identicamente zero**; um ajuste log–log nem faz sentido. Erro meu: não verifiquei se a quantidade podia ser não nula antes de formular a hipótese.

**Por que $c\equiv0$ (dedução no papel).** No código de Hayden–Preskill a entrada do canal complementar com estado maximamente misto produz o marginal $\mathcal N^c(\mathbb 1/l)=\mathbb 1/|E|$ (parte do estado maximamente misto de $L\otimes B$ passado por $U$ e traçado). Logo, para $k=1$ e $\sigma_\pm=\mathcal N^c(|\pm\rangle\langle\pm|)$ ($\operatorname{Tr}\sigma_\pm=1$):
$$\sigma_++\sigma_-=\frac{2}{|E|}\mathbb 1\ \Longrightarrow\ [\sigma_+,\sigma_-]=0\ \text{ para todo }U.$$
**H26 (corolário, no papel).** Com $\lambda_i$ os autovalores de $\sigma_+$ (em $[0,2/|E|]$): $F(\sigma_+,\sigma_-)=\sum_i\sqrt{\lambda_i\,(2/|E|-\lambda_i)}$ (fidelidade clássica entre as distribuições comutativas). Verificado numericamente (`test_h25_*`: $\sigma_++\sigma_-=\frac2{|E|}\mathbb 1$ e fórmula espectral até $10^{-8}$, Haar e Clifford, $d=1,2$, os três Paulis).

**Leitura.** (i) $F_a$ do código HP depende só do **espectro** de $\sigma_+$ (distância de $\sigma_+$ à identidade escalada), não de estrutura não comutativa; isso simplifica H20/H21 neste modelo. (ii) A pergunta fica **aberta**: o que controla ótimo$-$Petz? Uma candidata ainda não testada é a dispersão espectral de $\sigma_+$ (que já determina $F_a$); como $F_a$ determina $B$ e a folga $B-F_e$ mas não ótimo$-$Petz, não sei se basta.

**O que NÃO foi provado.** A identidade vale para o modelo HP ($k=1$, entrada maximamente mista no marginal do ambiente), **não** para um código arbitrário; nada sobre o que controla ótimo$-$Petz.

### 7.36 H27 refutada: a dispersão espectral de $\sigma_+$ não explica ótimo$-$Petz (`env_spectral_dispersion`)

`MODEL`. Seguindo §7.35: $u_i=\lambda_i\lvert E\rvert/2\in[0,1]$ ($\lambda_i$ autovalores de $\sigma_+$), $q_a=\frac1{\lvert E\rvert}\sum_iu_i(1-u_i)$, $q=\frac13\sum_aq_a$. **Verificação no papel antes de rodar:** $q=0$ em Clifford exato ($u\in\{0,1\}$), $q>0$ fora dele, $q=\frac14$ se $\sigma_+=\sigma_-=\mathbb 1/\lvert E\rvert$ (código cego para $P_a$).

> **H27 (formulada antes de rodar).** ótimo$-$Petz cresce monotonicamente com $q$. Critério: Spearman $\rho(q,\text{gap})>0{,}7$ em 100 códigos (60 Clifford perturbado $d=1$, $\theta\in[0{,}02;1]$; 20 Haar $d=1$; 20 Haar $d=2$; $k=1$, $n_B=3$; semente 7070). Refutação: $\rho\le0{,}7$.

**Resultado: H27 refutada, com sinal oposto:** $\rho=-0{,}69$ ($p\sim10^{-15}$); por família: Clifford perturbado $-0{,}80$, Haar $d=1$ $-0{,}63$, Haar $d=2$ $-0{,}93$.

**Leitura exploratória (pós-hoc, não testada como hipótese).** O gap médio por décimos de $q$ **não** é monótono: $4{,}5\times10^{-4}\to1{,}1\times10^{-5}\to3{,}4\times10^{-4}\to8{,}0\times10^{-4}\to5{,}3\times10^{-4}\to5\times10^{-6}\to1{,}6\times10^{-6}\to3\times10^{-7}\to3\times10^{-11}\to8\times10^{-14}$. Os extremos ($q\to0$ Clifford; $q\to\frac14$ cego) dão gap $\approx0$, o miolo é alto, e as famílias se separam por ordens de grandeza (Haar $d=1$: $\sim10^{-3}$; Haar $d=2$: $\sim10^{-6}$). Portanto: (i) ótimo$-$Petz **não é função de $q$ só**; (ii) um ajuste $\propto q(\frac14-q)$ também falha ($\rho=0{,}60$); (iii) a dependência em $d$ domina. Isto sugere (hipótese, não testada) que a variável relevante envolve $\lvert R\rvert/\lvert E\rvert$ além do espectro de $\sigma_+$.

**O que NÃO foi provado.** O que controla ótimo$-$Petz continua **aberto**. Só $k=1$, $n=4$, $n_B=3$; só 100 códigos; o ótimo é um limite inferior (§7.34).

### 7.37 ótimo$-$Petz em função de $d$: H28 refutada; Petz exatamente ótimo quando $\lvert E\rvert=2$ (H29)

`MODEL`. Ótimo = limite inferior de Reimpell–Werner (§7.34), com $m=4\lvert E\rvert$ Kraus e 300 iterações; conferi num código por ponto que $1500$ iterações dão o mesmo gap (até $4\times10^{-10}$, a escala resolvida).

> **H28 (formulada *depois* de ver um código por ponto; declarado).** $\log_{10}(\text{ótimo}-\text{Petz})$ é linear em $d$ com $\gamma\in[3{,}5;4{,}5]$ em $\text{gap}\propto(\lvert R\rvert/\lvert E\rvert)^{-\gamma}$, para $n_B=3$ e $n_B=4$, $\lvert\gamma_4-\gamma_3\rvert<0{,}5$, $R^2\ge0{,}95$. Refutação: qualquer um falhar.

**Resultado (semente 9090, 8 códigos por ponto, Haar, $k=1$): H28 refutada pelo critério declarado** ($R^2=0{,}895$ em ambos; $\gamma=10{,}3$ e $6{,}6$). Tabela da mediana do gap:

| $n_B$ | $d=1$ | $d=2$ | $d=3$ | $d=4$ |
|---|---|---|---|---|
| 3 | $6{,}8\times10^{-4}$ | $2{,}2\times10^{-6}$ | $\sim4\times10^{-16}$ ($\lvert E\rvert=2$) | — |
| 4 | $6{,}9\times10^{-4}$ | $2{,}3\times10^{-6}$ | $1{,}5\times10^{-8}$ | $\sim0$ ($\lvert E\rvert=2$) |

**Por que o ajuste falhou:** os pontos com $\lvert E\rvert=2$ têm gap **exatamente zero** (ruído de máquina), e o log-ajuste os tratava como pontos comuns. Eu devia ter declarado a exclusão antes; não o fiz, então a hipótese está refutada como formulada. **Excluindo-os (pós-hoc):** (i) o gap depende de $d$ e **não de $n_B$** (d=1: $6{,}8$ vs $6{,}9\times10^{-4}$; d=2: $2{,}2$ vs $2{,}3\times10^{-6}$); (ii) a queda por unidade de $d$ é $\sim2{,}5$ décadas ($d=1\to2$) e $\sim2{,}1$ ($d=2\to3$, só $n_B=4$): **não é exponencial pura** em $d$ (γ efetivo $\approx4{,}2$ e $3{,}5$); com 2–3 pontos não distingo leis de potência de outras.

> **H29 (formulada a partir do zero estrutural, testada em amostra nova).** Para Haar, $k=1$, $\lvert E\rvert=2$: $\lvert\text{ótimo}-\text{Petz}\rvert<10^{-12}$. Refutação: um código com gap $\ge10^{-12}$.

**Resultado (semente 1212):** $n_B=2,3,4$ ($d=n_B$), 8 códigos cada, **24 códigos**, $\max\lvert\text{gap}\rvert=2{,}1\times10^{-15}$. Controle $\lvert E\rvert=4$: gap $\ge5{,}9\times10^{-7}$ (o zero não é artefato do otimizador). **H29 não refutada.** O caso $d=0$ (§7.33, $F_e=B=\frac14$) também tem gap $0$, mas por outro motivo ($\lvert R\rvert<\lvert E\rvert$).

**O que NÃO foi provado.** *Por que* Petz é ótimo com $\lvert E\rvert=2$: não derivei. Provável ligação com $\lvert E\rvert=\lvert L\rvert$ (canal com dois operadores de Kraus), mas é palpite. Nada de $k\ge2$; $\lvert E\rvert=3$ não aplica ($\lvert E\rvert$ é potência de 2 neste modelo); a lei de decaimento do gap em $d$ continua indeterminada.

### 7.38 H30 refutada: o zero exato de H29 é específico de $k=1$ (`test_h30_*`)

`MODEL`. Pergunta (§7.37): Petz é exatamente ótimo por $\lvert E\rvert=2$, ou por $\lvert E\rvert\le\lvert L\rvert$? Teste com $k=2$ ($\lvert L\rvert=4$), Haar, $n_B=2,3$, 6 códigos por ponto, semente 4545.

> **H30 (formulada antes de rodar).** Petz é exatamente ótimo quando $\lvert E\rvert\le\lvert L\rvert$ ($\lvert E\rvert\in\{2,4\}$ para $k=2$) e não quando $\lvert E\rvert=8$. Refutação: gap $\ge10^{-10}$ com $\lvert E\rvert\in\{2,4\}$.

**Resultado: H30 refutada.** Ótimo$-$Petz ($k=2$): $\lvert E\rvert=8$: $5\times10^{-3}$ ($n_B=2$), $2\times10^{-4}$ ($n_B=3$); $\lvert E\rvert=4=\lvert L\rvert$: $1{,}3$–$3{,}0\times10^{-4}$ ($n_B=2$), $1{,}3$–$2{,}7\times10^{-6}$ ($n_B=3$) — **positivo**, então $\lvert E\rvert\le\lvert L\rvert$ não basta; $\lvert E\rvert=2$ ($k=2$): $7\times10^{-9}$–$5\times10^{-8}$ ($n_B=2$), $10^{-12}$–$2\times10^{-10}$ ($n_B=3$): minúsculo. **Verificação de convergência** (semente 4546, 3 códigos $k=2$, $\lvert E\rvert=2$, $n_B=2$): o gap é idêntico com 300, 1500 e 6000 iterações ($1{,}85\times10^{-8}$, $6\times10^{-10}$, $4{,}7\times10^{-8}$), enquanto o controle $k=1$, $\lvert E\rvert=2$ dá $\sim10^{-16}$. Logo o gap de $k=2$, $\lvert E\rvert=2$ é **real**, não falta de convergência (nem prova de que é diferente de zero para todo código: só 3 verificados e o do $n_B=3$ chega a $10^{-12}$).

**Consequência.** O zero exato de H29 é uma propriedade de $k=1$ (e $\lvert E\rvert=2$): **não** se generaliza como “Petz ótimo se $\lvert E\rvert\le\lvert L\rvert$” nem “se $\lvert E\rvert=2$”. A tendência de $k=2$ é de gap **pequeno e decrescente** com $\lvert E\rvert$, sem zero exato (que eu consiga ver).

**O que NÃO foi provado.** A razão do zero em $k=1$, $\lvert E\rvert=2$ (palpite de “qubit para qubit” não derivado); se o gap $k=2$, $\lvert E\rvert=2$ é diferente de zero para todo código; nada de $k\ge3$.

### 7.39 Por que $\lvert E\rvert=2$, $k=1$ é especial: redução a um canal de Pauli (3 parâmetros) (H31, H32; `pauli_complement_code`, `env2_pauli_probs`)

`MODEL` + dedução no papel (**não revisada pelo Opus**). Para $k=1$ e $\lvert E\rvert=2$ o canal complementar $\mathcal N^c$ é um canal **qubit→qubit unital** ($\sigma_++\sigma_-=\mathbb 1$, §7.35), logo $\mathcal N^c(\sigma_a)=\sum_iM_{ia}\sigma_i$ com $M\in\mathbb R^{3\times3}$ (a imagem de $\mathbb 1$ é $\mathbb 1$). Passos da redução:

1. *$F_e$ é invariante* por rotações unitárias do qubit lógico (absorve-se $u^T$ na recuperação, pois $(u\otimes1)\Phi=(1\otimes u^T)\Phi$), por unitárias em $E$, e por isometrias em $R$ (Stinespring é único módulo isometria em $R$; vale para Petz com $\sigma=\mathbb 1/l$ e para o ótimo).
2. Rotações em $L$ e $E$ agem em $M$ por $SO(3)\times SO(3)$: $M=U\,\mathrm{diag}(s_1,s_2,s_3)W^T$ com $s_i$ valores singulares **com sinal**.
3. Um canal unital de qubit é, a menos dessas rotações, um canal de Pauli com $p=\frac14(1+s_1+s_2+s_3,\ 1+s_1-s_2-s_3,\ 1-s_1+s_2-s_3,\ 1-s_1-s_2+s_3)$ (positividade completa $\Leftrightarrow p\ge0$).
4. O Stinespring de $\mathcal N^c$ com Kraus $\sqrt{p_j}\sigma_j$ é $V_p|\psi\rangle=\sum_j\sqrt{p_j}\,(\sigma_j|\psi\rangle)_E\otimes|j\rangle_R$ ($r=4$).

Logo $F_e(\mathrm{Petz})$ e $F_e(\text{ótimo})$ de **todo** código HP com $k=1$ e $\lvert E\rvert=2$ são funções de $p\in\Delta^3$ **só** (qualquer $n_B$, $d$, $\lvert R\rvert$): três números, não um código de dimensão $2^{n}$.

> **H32 (formulada antes de rodar, amostra nova).** $F_e(\mathrm{Petz})$ de um código Haar com $\lvert E\rvert=2$ coincide com o de $V_p$ ($p$ a partir de $M$) até $10^{-8}$, e $p\ge-10^{-10}$. **H31:** Petz é ótimo em $V_p$ ($\lvert\text{ótimo}-\text{Petz}\rvert<10^{-10}$) para $p$ qualquer.

**Resultado.** H32: 20 códigos Haar ($n_B=2,3,4$, semente 6262): $\max\lvert F_e(\text{Haar})-F_e(V_p)\rvert=2\times10^{-15}$, $\min p=0{,}11$ (interior do simplex). H31: 104 valores de $p$ (100 Dirichlet(1,1,1,1) + $p=(1,0,0,0)$, $(0{,}97,0{,}01,0{,}01,0{,}01)$, $(\frac14)^4$, $(0,0,\frac12,\frac12)$; semente 6161): $\max\lvert\text{ótimo}-\text{Petz}\rvert=1{,}3\times10^{-15}$. **Nenhuma refutada.** (Antes de declarar H31, eu tinha visto 5 casos por exploração; os 104 acima são amostra nova.)

**Leitura (inferência).** Isto explica por que $k=1$, $\lvert E\rvert=2$ é “especial”: o problema colapsa para 3 parâmetros com simetria de Pauli, onde a recuperação ótima pode ser tomada covariante (o twirl de Pauli preserva $F_e$ por linearidade e Petz já é covariante). Em $k=2$, $\lvert E\rvert=4$ o canal complementar tem 15 direções e a redução por valores singulares **não** existe (H30). **Não derivei** que Petz é ótimo nessa família: é a conjectura H31, agora com 3 parâmetros em vez de $2^n$.

**O que NÃO foi provado.** Petz ótimo em $V_p$ (H31: numérico); a redução (1)–(4) é de papel, não revisada pelo Opus nem formalizada; $k\ge2$.

### 7.40 A $F_e$ ótima como fidelidade com o complementar (H34); Petz é ótimo no canal de Pauli (H31 deduzida); H33 refutada

`MODEL` + dedução no papel (revisada pelo Opus; **não formalizada em Lean**; referência citada de memória, **não conferida na fonte**).

**Identidade (B), H34.** Seja $J_c=(\mathrm{id}_L\otimes\mathcal N^c)(\lvert\Phi\rangle\langle\Phi\rvert)$ a Choi normalizada do complementar ($\operatorname{Tr}J_c=1$) e $F(\rho,\sigma)=\lVert\sqrt\rho\sqrt\sigma\rVert_1$. Então
$$\max_{\mathcal R}F_e(\mathcal R\circ\mathcal N)\;=\;\max_{\omega}\,F\bigl(J_c,\ \tfrac{\mathbb 1_L}{l}\otimes\omega\bigr)^2,\qquad\omega\ \text{estado de }E.$$
*Esboço por Uhlmann (revisão do Opus):* $\lvert\psi\rangle_{LRE}=(\mathbb 1\otimes V)\lvert\Phi\rangle$ purifica $J_c$, e $\lvert\Phi\rangle_{LL'}\otimes\lvert\varphi\rangle_{EE'}$ purifica $\frac{\mathbb 1}{l}\otimes\omega$; por Uhlmann, $\max_{\text{purif.}}\lvert\langle\cdot\rangle\rvert^2=F^2$ e a isometria $R\to L'E'$ que realiza o máximo é o Stinespring da recuperação ótima (a parte $R\to L$ com a $E'$ traçada). Vale a atribuição (de memória do Opus, a conferir): Bény & Oreshkov, PRL 104, 120501 (2010); a de Kretschmann–Schlingemann–Werner (IEEE TIT 54, 1708) trata outra quantidade (pior caso, norma cb).

> **H34 (formulada antes de rodar, amostra nova).** $F_e$ ótima (Reimpell–Werner, §7.34) $=\max_\omega F(J_c,\mathbb 1/l\otimes\omega)^2$ até $10^{-6}$. **Resultado:** 21 códigos ($k=1,2$; Haar e Clifford; $d$ variado; semente 7373): $\max\lvert\Delta\rvert=6{,}9\times10^{-9}$. **Não refutada** (concorda com a prova por Uhlmann).

> **H33 (formulada antes de rodar).** $F_e(\mathrm{Petz})=F(J_c,\frac{\mathbb 1}{l}\otimes\mathcal N^c(\frac{\mathbb 1}{l}))^2$ (Petz = escolha $\omega=\sigma_E$). **Refutada:** diferença até $5{,}3\times10^{-3}$ (Haar, $|E|=8$, $F_e$(Petz) $=0{,}75676$ vs $0{,}75147$); a igualdade só vale em casos simétricos (Clifford; $k=1$, $\lvert E\rvert=2$). Nos dados, $F^2(\sigma_E)\le F_e(\mathrm{Petz})\le F_e(\text{ótimo})$ em todos os 21 casos (observação, não testada como hipótese).

**Petz é ótimo no canal de Pauli (H31, agora dedução de papel).** Código $V_p$ (§7.39), $\sigma_0=\mathbb 1,\sigma_1=X,\sigma_2=Y,\sigma_3=Z$.
- *(A) Petz.* $\mathcal N(\rho)_{jk}=\sqrt{p_jp_k}\operatorname{Tr}(\sigma_k\sigma_j\rho)$, $\mathcal N(\mathbb 1/2)=\operatorname{diag}(p)$, $\mathcal N^\dagger(Y)=\sum_{jk}\sqrt{p_jp_k}\,Y_{jk}\,\sigma_j\sigma_k$ (índices renomeados em relação à fórmula anterior; equivalente). Com $\sigma=\mathbb 1/2$: $\mathcal R(X)=\frac12\sum_{jk}X_{jk}\sigma_j\sigma_k$, **independente de $p$** (canal transposto). Escrevendo $\sigma_j\sigma_k=c_{jk}\sigma_{j\oplus k}$ ($\oplus$ = XOR com $I{=}0,X{=}1,Y{=}2,Z{=}3$), $\sigma_k\sigma_j=\bar c_{jk}\sigma_{j\oplus k}$, cada termo de $\Lambda(\sigma_b)$ carrega $\bar c\,c=\lvert c\rvert^2=1$ (as fases se cancelam). Logo $\Lambda$ é Pauli-diagonal, $\Lambda_{00}=1$ e, para $b\ne0$:
$$\Lambda_{bb}=\sum_{(j,k)\ \text{ordenados},\ j\oplus k=b}\sqrt{p_jp_k}=2\bigl(\sqrt{p_Ip_b}+\sqrt{p_{b'}p_{b''}}\bigr),$$
$b',b''$ os outros dois. Daí $F_e(\mathrm{Petz})=\frac14\bigl(1+\sum_{b\ne0}\Lambda_{bb}\bigr)=\frac14\bigl(1+2\sum_{j<k}\sqrt{p_jp_k}\bigr)=\frac14\bigl(\sum_j\sqrt{p_j}\bigr)^2$. (Se algum $p_j=0$, $\mathcal N(\sigma)$ não é inversível: usa-se a pseudo-inversa no suporte; o resultado é o mesmo.) Conferido: `test_pauli_family_closed_form_*` ($\Lambda_{bb}$ dos três Paulis e $F_e$ até $10^{-10}$).
- *(C) Ótimo.* $J_c=\sum_jp_j\lvert\Phi_j\rangle\langle\Phi_j\rvert$ (Bell, ortogonais) é invariante por $\sigma_i\otimes\sigma_i^{*}$ ($\sigma^*=\pm\sigma$); a média $\frac14\sum_i\sigma_i\omega\sigma_i=\mathbb 1/2$ e a concavidade de $\omega\mapsto F(J_c,\frac12\otimes\omega)$ (afim dentro de $F$, côncava no 2º argumento) dão $F(J_c,\frac12\otimes\frac12)\ge F(J_c,\frac12\otimes\omega)$; $F\ge0$ permite elevar ao quadrado. Com $F(J_c,\mathbb 1/4)=\frac12\sum_j\sqrt{p_j}$: $\max F_e=\frac14(\sum_j\sqrt{p_j})^2=F_e(\mathrm{Petz})$. **Petz é ótimo em $V_p$.** (O valor ótimo sai de (B)+(C) sem (A); (A) mostra que Petz o atinge.)

**Com H32 (§7.39), isso explica o zero de H29** ($k=1$, $\lvert E\rvert=2$) e por que ele não existe em $k=2$ (H30): sem a redução a $V_p$ e sem o grupo de Pauli que fixa $\omega=\mathbb 1/2$, o $\omega$ ótimo difere de qualquer escolha “natural” e Petz perde algo.

**O que NÃO foi provado.** (i) A identidade (B): esboço por Uhlmann (revisado) e 21 casos numéricos, **sem** conferir a referência nem formalizar; (ii) a redução HP$\to V_p$ (H32): conferida numericamente em 20 códigos, a dedução de papel (§7.39) **não foi revisada pelo Opus**; (iii) nada sobre $k\ge2$ além de H30; (iv) a ordem $F^2(\sigma_E)\le$ Petz $\le$ ótimo é só observada.

### 7.41 O $\omega^*$ ótimo está a distância $\delta$ de $\sigma_E$: $g_1\propto\delta^{1{,}7}$ entre códigos, $\propto t^2$ dentro de um código (H35, H35b refutadas como declaradas)

`MODEL`. Pela identidade (B) (§7.40), $F_e^{\rm ótimo}=F^2(\omega^*)$ com $F^2(\omega):=F(J_c,\frac{\mathbb 1}{l}\otimes\omega)^2$. Tomo $g_1=F^2(\omega^*)-F^2(\sigma_E)$, $\sigma_E=\mathcal N^c(\mathbb 1/l)$, $\delta=\lVert\omega^*-\sigma_E\rVert_F$. (Eu havia proposto “ótimo$-$Petz $\propto\delta^2$”; isso estava mal formulado, pois H33 mostra que Petz **não** é $F^2(\sigma_E)$; $g_1$ é a quantidade bem definida.)

**Argumento de papel (esperado):** $\omega^*$ interior e $F^2$ suave ⇒ $g_1\approx\frac12\delta^2\hat h$ (curvatura $\hat h$ na direção do segmento).

> **H35 / H35b (formuladas antes de rodar).** Inclinação log–log de $g_1$ contra $\delta$ em $[1{,}8;2{,}2]$: H35 em 30 códigos Haar ($k=1,n_B=3,d=1$, semente 8484); H35b em 60 códigos Clifford perturbado ($\theta\in[0{,}05;1]$, semente 8585), **excluindo** (declarado antes) $\delta<10^{-4}$ ou $\omega^*$ com autovalor mínimo $\le10^{-3}$. Refutação: fora do intervalo.

**Resultado: ambas refutadas.** H35: inclinação $1{,}68$ ($r=0{,}976$), mas $\delta$ só varia $4{,}5\times10^{-2}$ a $7{,}6\times10^{-2}$ (fator 1,7: pouco poder). H35b: inclinação $1{,}66$ ($r=0{,}971$) em 3 décadas de $\delta$ ($1{,}3\times10^{-4}$ a $0{,}13$; 59/60 usados; nenhum $\omega^*$ na fronteira). Ou seja, **entre códigos** $g_1\propto\delta^{1{,}7}$, não $\delta^2$.

**Diagnóstico (pós-hoc, não declarado).** Dentro de **cada** código, $g(t)=F^2(\omega^*)-F^2(\omega^*+t(\sigma_E-\omega^*))$ para $t=0{,}05,\dots,0{,}8$ dá inclinação $1{,}97$–$1{,}99$ em 6 códigos Haar: **quadrático**, como o argumento de papel prevê. A inclinação entre códigos reflete a **curvatura $\hat h$ que varia entre códigos** (consistente com $\hat h\propto\delta^{-0{,}3}$: códigos mais perto de Clifford, com $J_c$ quase singular, têm curvatura maior) — **inferência**, não testada separadamente. O critério declarado misturava as duas coisas; a refutação vale para a lei entre códigos, que o argumento nunca implicou.

**Observação adicional.** Nos 30 códigos de H35, $F^2(\sigma_E)\le F_e(\mathrm{Petz})\le F_e(\text{ótimo})$ sempre; Petz recupera em média $87\%$ de $g_1$ (média de $(\mathrm{Petz}-F^2(\sigma_E))/g_1$). Sem teste prospectivo.

**O que NÃO foi provado.** A ordem $F^2(\sigma_E)\le$ Petz $\le$ ótimo; que $\hat h$ explica a inclinação entre códigos; $87\%$ como constante (só 30 códigos, uma família).

### 7.42 Fração $\varphi$ de $g_1$ que Petz recupera: constante em Haar por concentração de medida, não por Petz (H36, H37)

`MODEL`. Pergunta (§7.41): por que Petz recupera $\approx87\%$ de $g_1=F^2(\omega^*)-F^2(\sigma_E)$? Defino $\varphi=\dfrac{F_e(\mathrm{Petz})-F^2(\sigma_E)}{g_1}$. **Reparametrização** (não é um resultado): se $F^2$ ao longo de $\sigma_E+s(\omega^*-\sigma_E)$ vale $f_0+g_1(2s-s^2)$, então $\varphi=2s-s^2$, $s=1-\sqrt{1-\varphi}$. Isto **não** testa que Petz está nesse segmento: $s$ é só outro nome de $\varphi$.

> **H36 (formulada antes de rodar, amostra nova, semente 9191).** Em Haar ($k=1$, $n_B=3$), $\operatorname{dp}(s)<0{,}05$ dentro de cada $d$ ($d=1,2$; 30 códigos cada) e $\varphi\in[0{,}5;1]$. Refutação: o contrário. Chamar $s$ de lei exigiria também que $s$ fosse o mesmo (dentro de $0{,}1$) entre $d$.

**Resultado H36: não refutada, mas pouco informativa.** $d=1$: $\varphi=0{,}863\ [0{,}813;0{,}922]$, $s=0{,}631\pm0{,}034$; $d=2$: $\varphi=0{,}983\ [0{,}959;0{,}991]$, $s=0{,}873\pm0{,}025$. $s$ **difere em $0{,}24$** entre $d=1$ e $2$ (> $0{,}1$): não é universal; sobe com $d$ (coerente com o gap ótimo$-$Petz cair com $d$, §7.37).

> **H37 (minha previsão, formulada antes de rodar).** Numa família que varia muito (Clifford perturbado, $d=1$, $\theta\in[0{,}05;1]$, 60 códigos, semente 9292), $\varphi$ **não** é constante: $\operatorname{dp}(\varphi)\ge0{,}05$. Se $<0{,}05$, a constância em Haar seria uma propriedade de Petz e não artefato.

**Resultado H37: prevista, confirmada.** 54/60 códigos com $g_1>10^{-6}$: $\varphi=0{,}890$, $\operatorname{dp}=0{,}198$, faixa $[0{,}148;\,0{,}999]$; por faixa de $\theta$: $0{,}93\pm0{,}18$, $0{,}86\pm0{,}24$, $0{,}87\pm0{,}17$. Logo a constância de $\varphi$ em Haar vem de **concentração de medida** (os códigos Haar são parecidos entre si), e não de uma propriedade de Petz.

**O que se mantém.** $\varphi\in[0,1]$, isto é, $F^2(\sigma_E)\le F_e(\mathrm{Petz})\le F_e(\text{ótimo})$, em **todos** os 54 códigos de Clifford perturbado ($0{,}15\le\varphi\le0{,}999$) e nos 150+ Haar: uma segunda família muito diferente. É observação robusta, **não** teorema.

**O que NÃO foi provado.** A ordem acima; por que $\varphi\approx0{,}87$ em Haar $d=1$ e $\approx0{,}98$ em $d=2$; que Petz esteja no segmento $\sigma_E\to\omega^*$ (nem testei).

### 7.43 A folga $B-F_e(\mathrm{Petz})$ até $n=8$ (H38, numérica)

`MODEL`. §7.32 mediu a folga até $n_B=5$ ($n=6$). Aqui estendo a $n_B=6,7$ ($n=7,8$; $|R|=2^{n_B+1}$, $|E|=2^{n_B}$), Haar, $k=1$, $d=1$, 8 códigos por ponto, semente 1414. Só Petz e a cota $B$ (sem otimização), então escala.

> **H38 (formulada antes de rodar).** A folga fica em $[0{,}125;\,0{,}140]$ em $n_B=6,7$ (crescimento lento, sem passar de $0{,}15$) e não cai abaixo de $0{,}1244$ (valor de §7.32 em $n_B=5$). Refutação: média fora de $[0{,}125;0{,}14]$ ou queda abaixo de $0{,}1244$.

**Resultado:**

| $n_B$ | $n$ | $F_e(\mathrm{Petz})$ | $B$ | folga $\pm$ dp |
|---|---|---|---|---|
| 5 | 6 | $0{,}7647$ | $0{,}8881$ | $0{,}1234\pm0{,}0020$ |
| 6 | 7 | $0{,}7660$ | $0{,}8905$ | $0{,}1245\pm0{,}0014$ |
| 7 | 8 | $0{,}7647$ | $0{,}8906$ | $0{,}1259\pm0{,}0004$ |

**H38 refutada pelo critério declarado, por margem mínima:** em $n_B=6$ a média ($0{,}1245$) fica $0{,}0005$ abaixo do meu limite inferior ($0{,}125$), do tamanho do erro padrão da média ($0{,}0014/\sqrt8\approx0{,}0005$). O limite era apertado demais; **não o ajusto depois**. Substantivamente: $F_e(\mathrm{Petz})\approx0{,}765$ **constante** de $n=6$ a $n=8$ (coerente com H14: $1-F_e$ depende de $d$, não de $n_B$) e a folga é plana a menos de $\sim0{,}002$ ($+0{,}0013$ por qubit, menor que o desvio de amostra). O dp cai com $n$ (concentração de medida).

**O que isso diz e não diz.** (i) A **cota** $\Lambda_{bb}\le F$ (§7.30) é estrutural, vale para qualquer $n$; aqui só se verificou que $B>F_e$ em todos os códigos (mín da folga $>0{,}12$). (ii) A **estabilização** da folga é numérica, até $n=8$, uma família (Haar, $d=1$): não prova nada para $n\to\infty$. (iii) Folga $\ne$ subotimalidade: §7.34 mostrou que $B$ é frouxa por $\sim0{,}11$ e Petz está a $\sim6\times10^{-4}$ do ótimo em $n=4$; **não** repeti o ótimo em $n=8$ (custo), então não sei se Petz continua quase ótimo ali.

**O que NÃO foi provado.** Qualquer coisa em $n\to\infty$; a quase-otimalidade de Petz em $n\ge6$; outras famílias (Clifford, $k\ge2$) em $n\ge7$.

### 7.44 Petz continua quase ótimo em $n=6,7$ (H39, numérica)

`MODEL`. §7.34 mediu ótimo$-$Petz $\approx6\times10^{-4}$ em $n=4$ (Haar, $k=1$, $d=1$). Repito em $n_B=5,6$ ($n=6,7$; $|R|=64,128$, $|E|=32,64$), com Reimpell–Werner partindo de Petz ($m=4\lvert E\rvert$ Kraus, 150 iterações; num código a 300 iterações não muda), 6 códigos por ponto, semente 1515. Escolhi essa rota (e não a identidade (B)) porque o custo por iteração é $O(m\lvert E\rvert)$ traços de matrizes $2\times\lvert R\rvert$, sem raízes de matrizes grandes (§7.40).

> **H39 (formulada antes de rodar).** ótimo$-$Petz $\in[2\times10^{-4},\,2\times10^{-3}]$ em $n_B=5,6$. Refutação: média fora do intervalo, ou ótimo $<$ Petz (seria bug).

**Resultado: não refutada.**

| $n_B$ | $n$ | ótimo$-$Petz (média; mín–máx) |
|---|---|---|
| 3 (§7.34) | 4 | $6\times10^{-4}$ |
| 5 | 6 | $7{,}5\times10^{-4}$ ($6{,}4$–$8{,}0\times10^{-4}$) |
| 6 | 7 | $7{,}8\times10^{-4}$ ($7{,}4$–$8{,}6\times10^{-4}$) |

**Evidência de que é o ótimo global (não prova):** num código de cada tamanho, um início aleatório (300 iterações, sem Petz) chega ao mesmo $F_e$ do início em Petz até a 6ª casa ($0{,}779051$; $0{,}766768$).

**Leitura.** A distância de Petz ao ótimo é pequena e **quase plana** em $n$ ($6$, $7{,}5$, $7{,}8\times10^{-4}$: sobe devagar e satura), e sempre bem abaixo da folga de $B$ ($0{,}12$): a folga de §7.32/§7.43 é frouxidão da cota, não subotimalidade de Petz, até $n=7$. É consistente com concentração de medida em Haar (códigos parecidos).

**O que NÃO foi provado.** Nada para $n\to\infty$; uma família só (Haar, $d=1$); a otimalidade global (sem condição dual); $k\ge2$ e Clifford perturbado em $n\ge6$.

### 7.45 Cota inferior fechada da $F_e$ ótima, sem otimização (`fe_lower_closed`, H40, numérica)

`MODEL` + dedução no papel (condicional a (B), §7.40). Em (B), $\omega=\mathbb 1/e$ é uma escolha viável de $\omega$, então
$$F_e^{\rm ótimo}\ \ge\ F\bigl(J_c,\tfrac{\mathbb 1}{le}\bigr)^2=\frac{\bigl(\operatorname{Tr}\sqrt{J_c}\bigr)^2}{l\,e}=\frac{\bigl(\sum_i\sqrt{\lambda_i}\bigr)^2}{l\,e},$$
com $\lambda_i$ os autovalores de $J_c$ ($F(\rho,\mathbb 1/N)=\operatorname{Tr}\sqrt\rho/\sqrt N$). No modelo HP $\sigma_E=\mathcal N^c(\mathbb 1/l)=\mathbb 1/e$ (§7.35), então isto **é** $F^2(\sigma_E)$ de §7.41. Só precisa do espectro de $J_c=WW^\dagger/l$, cujos autovalores não nulos são os de uma matriz $r\times r$: não exige recuperação nem otimização.

*Sobre minha sugestão anterior.* Propus esse estimador esperando erro $\sim10^{-3}$; **estava errado**: $g_1$ já tinha sido medido em $3$–$8\times10^{-3}$ ($n=4$, §7.41).

> **H40 (formulada antes de rodar).** ótimo$-(\sum\sqrt{\lambda_i})^2/(le)\in[3\times10^{-3},\,1{,}2\times10^{-2}]$ em $n=4$ e $n=6$ (Haar, $k=1$, $d=1$, 6 códigos cada, semente 1616); o fechado coincide com $F^2(\sigma_E)$ numérico até $10^{-8}$; e o estimador não excede o ótimo. Refutação: o contrário.

**Resultado: não refutada.** $n=4$: erro $4{,}9\times10^{-3}$ ($3{,}6$–$5{,}8\times10^{-3}$); $n=6$: $5{,}3\times10^{-3}$ ($4{,}8$–$5{,}9\times10^{-3}$); $\lvert\text{fechado}-F^2(\sigma_E)\rvert\le2\times10^{-15}$. Petz fica entre os dois ($\mathrm{Petz}-\text{estimador}=4{,}3$ e $4{,}5\times10^{-3}$), $\varphi\approx0{,}86$ (§7.42).

**Leitura.** O estimador fechado erra $\sim0{,}5\%$ de $F_e$ ($\approx0{,}77$) e esse erro é **quase plano** em $n$; Petz erra $\sim8\times10^{-4}$ (§7.44), seis vezes menos, mas exige construir $\mathcal R$. Para uma estimativa de ordem de grandeza da $F_e$ ótima em $n$ grande, o fechado basta; para quantidades finas, não.

**O que NÃO foi provado.** (B) (§7.40); o erro de $0{,}5\%$ para $n\to\infty$, ou em Clifford/$k\ge2$/$d\ne1$ (só Haar, $d=1$); que a cota seja justa em geral (em Clifford vale com igualdade quando $F_a\in\{0,1\}$? **não testei**).

### 7.46 Gradiente de $F^2$ em $\omega=\mathbb 1/e$: H41 e H42 refutadas; $\kappa$ depende de $d$ (`grad_f2_uniform_norm`)

`MODEL`. Pergunta (§7.45): o erro do estimador fechado vem de $\omega^*\ne\mathbb 1/e$; qual a escala do gradiente de $F^2(\omega)=F(J_c,\frac{\mathbb 1}{l}\otimes\omega)^2$ em $\omega=\mathbb 1/e$ (projetado nas direções hermitianas de traço nulo)? Derivadas centrais numéricas ($h=10^{-5}/e$), base ortonormal de Frobenius.

> **H41 (formulada antes de rodar).** $\gamma(e)=e\lVert G\rVert_F/F^2$ decai como $e^{-p}$, $p\in[0{,}2;0{,}8]$ (central $-0{,}5$), em Haar $k=1$, $d=1$, $e=8,16,32,64$ (6 códigos cada, semente 1717). Refutação: inclinação fora de $[-0{,}8;-0{,}2]$.

**Resultado H41: refutada por larga margem.** $\gamma=1{,}80;\ 5{,}03;\ 13{,}98;\ 39{,}81$; inclinação **$+1{,}49$** (cresce). Minha normalização ($\cdot e$) estava errada.

**Observação pós-hoc (vista depois de refutar H41).** $\kappa=\lVert G\rVert_F/(\sqrt e\,F^2)=0{,}0797;\ 0{,}0787;\ 0{,}0773;\ 0{,}0777$ (variação de $3\%$ em $e=8$–$64$): é a sensibilidade de $F^2$ à perturbação **relativa** $\varepsilon=\lVert\Delta\omega\rVert_F/\lVert\omega\rVert_F$ ($\lVert\mathbb 1/e\rVert_F=1/\sqrt e$), independente de $e$ em $d=1$.

> **H42 (prospectiva, formulada a partir dessa observação).** Em $d=2$ ($e=4,8,16$; $n_B=3,4,5$; semente 1818; 6 códigos) $\kappa$ é constante em $e$ com variação relativa $<5\%$ (valor não previsto).

**Resultado H42: refutada.** $\kappa=0{,}0123\pm0{,}0036;\ 0{,}0135\pm0{,}0023;\ 0{,}0146\pm0{,}0003$: variação $17\%$ (sobe devagar; em $e=4$ o dp é grande, então parte pode ser efeito de tamanho pequeno — não separei).

**O que resta.** (i) $\kappa$ depende **fortemente de $d$**: $\sim0{,}078$ ($d=1$) vs $\sim0{,}013$ ($d=2$), razão $\sim6$, coerente com $g_1$ muito menor em $d=2$ (§7.37); (ii) em $d=1$ é plano até $e=64$ (3%); em $d=2$ não é (17%). Nada disso é lei: uma observação pós-hoc, um teste prospectivo (em outro $d$) refutado. (iii) O que o resultado **não** mostra: relação quantitativa $g_1\approx\frac12\hat h\delta^2$ com $\hat h$ e $\delta$ medidos aqui (a Hessiana não foi calculada).

**O que NÃO foi provado.** Qualquer lei para $\kappa(e,d)$; o valor de $\hat h$; $e>64$; Clifford/$k\ge2$.

### 7.47 Síntese: o que as §7.29–§7.46 (H18–H42) estabelecem, o que refutam, e como não me enganar de novo

Leia esta seção antes das §7.29–§7.46. Como na §7.27: diz **de que tipo** é cada afirmação. Nenhuma é teorema em Lean. Todas valem para o modelo Hayden–Preskill (HP) de poucos qubits ($n\le8$; $k=1$ salvo menção) e não dizem nada sobre um buraco negro real.

**O que se sustenta**

| # | Afirmação | Tipo | Onde |
|---|---|---|---|
| 1 | Para **toda** recuperação $\mathcal R$ e todo par de Paulis lógicos anticomutantes $(a,b)$: $\lVert\Lambda(\lvert +\rangle\langle-\rvert )\rVert_1\le F(\sigma_+,\sigma_-)$, logo $\Lambda_{bb}\le F_a$ ($F=\lVert\sqrt\rho\sqrt\sigma\rVert_1$ dos estados do ambiente) | **dedução no papel** (lema das purificações + monotonia de $F$), revisada pelo Opus; numérico em $\ge2\,900$ pares (Clifford, perturbado, Haar, recuperações aleatórias) | §7.29–7.30 |
| 2 | $F_e(\mathcal R\circ\mathcal N)\le B=\frac14(1+\sum_b\min_{a\perp b}F_a)$ ($k=1$); exata em Clifford, **frouxa** em Haar ($0{,}12$ em $d=1$, estável até $n=8$; pico em $d=1$, nula em $d=0$) | consequência de 1 + numérico | §7.31–7.33, 7.43 |
| 3 | $F_e^{\rm ótima}=\max_\omega F(J_c,\frac{\mathbb 1}{l}\otimes\omega)^2$ (identidade por entrada, atribuída a Bény–Oreshkov **de memória**) | esboço por Uhlmann (Opus) + $31$ códigos a $\le10^{-8}$; **referência não conferida** | §7.40 |
| 4 | Petz em Haar fica a $\sim6$–$8\times10^{-4}$ do ótimo, **plano** de $n=4$ a $7$ ($d=1$); não é exatamente ótimo | numérico (Reimpell–Werner; início aleatório concorda) | §7.34, 7.44 |
| 5 | $k=1$, $\lvert E\rvert=2$: todo código HP $\equiv$ canal de Pauli ($p$ dos valores singulares com sinal de $M$); $F_e(\mathrm{Petz})=\frac14(\sum_j\sqrt{p_j})^2=F_e^{\rm ótima}$ (explica o zero exato) | dedução no papel (parte revisada pelo Opus; a **redução** HP$\to V_p$ não) + numérico | §7.39–7.40 |
| 6 | No modelo HP, $\sigma_++\sigma_-=\frac2{\lvert E\rvert}\mathbb 1$, logo $[\sigma_+,\sigma_-]=0$ e $F=\sum_i\sqrt{\lambda_i(2/\lvert E\rvert-\lambda_i)}$ | dedução no papel + teste a $10^{-8}$ | §7.35 |
| 7 | $F_e^{\rm ótima}\ge(\sum\sqrt{\lambda_i})^2/(l\,e)$ ($\lambda_i$ de $J_c$), erro $\approx5\times10^{-3}$, plano em $n=4,6$ | cond. a 3 + numérico | §7.45 |

**O que foi refutado (e por que importa)**

| Hipótese | Resultado | Lição |
|---|---|---|
| "H18 refutada" (PR #61) | era **bug meu** (`eigh` num Pauli anti-hermitiano); corrigido em #62 | testar entradas hermitianas; um resultado impossível (Λ$\approx$1 com $F\approx$0) denuncia o bug |
| H25 (comutador explica ótimo$-$Petz) | variável $\equiv0$ no modelo HP | verificar se a variável pode ser $\ne0$ **antes** de prever |
| H27 (dispersão espectral de $\sigma_+$) | Spearman $-0{,}69$, não monótona | uma só variável não explica; $d$ domina |
| H28 (lei de potência em $\lvert R\rvert/\lvert E\rvert$) | refutada por pontos $\lvert E\rvert=2$ de gap 0 que não excluí | declarar exclusões **antes** |
| H30 ("Petz ótimo se $\lvert E\rvert\le\lvert L\rvert$") | falso em $k=2$ | o zero exato é só de $k=1$ |
| H33 (Petz $=F^2(\sigma_E)$) | difere até $5\times10^{-3}$ | Petz $\ne$ ponto $\omega=\sigma_E$ |
| H35/H35b ($g_1\propto\delta^2$ entre códigos) | $1{,}68$ e $1{,}66$; dentro de um código é $1{,}97$–$1{,}99$ | lei **local** $\ne$ lei **entre** códigos |
| H41/H42 (gradiente em $\omega=\mathbb 1/e$) | $e^{+1{,}49}$; $17\%$ de variação | normalização escolhida sem checar |
| H38 | refutada por $0{,}0005$ (limite apertado demais) | não ajusto o critério depois |
| (antes) H13 ($1-F_e\propto1/\lvert R\rvert$) | refutada | — |

**Observações sem teste prospectivo.** $F^2(\sigma_E)\le F_e(\mathrm{Petz})\le F_e^{\rm ótima}$ em todos os $\sim150$ códigos (inclusive Clifford perturbado); $\varphi\approx0{,}87$ em Haar $d=1$ e $\approx0{,}98$ em $d=2$ é **concentração de medida** (em Clifford perturbado $\varphi$ varia de $0{,}15$ a $1{,}00$); $\kappa=\lVert G\rVert_F/(\sqrt e\,F^2)\approx0{,}078$ ($d=1$) é plano até $e=64$ mas não em $d=2$.

**Como não me enganar de novo (minha leitura do padrão; $\approx$20 previsões, classificadas *depois*, então é impressão e não estatística).** As previsões que acertaram vinham de **identidade ou simetria** (H20, H21, H29–H32, H34); as que erraram eram **extrapolações de tendência** vistas em $n\le4$ ou normalizações escolhidas sem verificar (H27, H28, H41, H42, partes de H35). Protocolo adotado a partir de agora, antes de rodar qualquer hipótese: (1) a previsão decorre de uma **identidade/simetria** (cite qual) ou de um **padrão observado**? (2) se é padrão: a variável pode ser $\ne0$ e varia no conjunto testado? (3) exclusões e limiares declarados **antes**; (4) amostra e semente novas, e **outro valor** de um parâmetro estrutural ($d$, $k$) para separar concentração de medida de lei; (5) separar lei **local** (dentro de um código) de lei **entre** códigos.

**O que continua em aberto.** (i) Formalizar 1 e a identidade 3 (exigem fidelidade/Uhlmann, ausentes do Mathlib); conferir a referência de 3. (ii) $k\ge2$ para tudo acima exceto a refutação de H30 e H34. (iii) Uma cota que use a complementaridade entre $F_X,F_Y,F_Z$ (não derivada; $B$ perde $0{,}12$). (iv) Por que Petz recupera $87\%$/$98\%$ de $g_1$. (v) Qualquer coisa em $n\to\infty$.


---

### 7.48 Canal de Pauli $V_p$: $\Lambda_b=F_a\cos\alpha$ (Cauchy–Schwarz) e de onde vem a folga de $B$ (H43)

**Contexto.** Na família $V_p$ (§7.39; $k=1$, $\lvert E\rvert=2$, complemento de Pauli com probabilidades $p_I,p_X,p_Y,p_Z$), escreva $u_j=\sqrt{p_j}$, $\sum u_j^2=1$. A cota $B=\frac14\bigl(1+\sum_b\min_{a\ne b}F_a\bigr)$ (H21, §7.31) tem folga $B-F_e(\mathrm{Petz})$ de até $\approx0{,}12$ em Haar $d=1$ (§7.35); aqui explico a folga **neste modelo**.

**Expressões (papel, conferidas numericamente).** Com $s_Z=p_I-p_X-p_Y+p_Z$ (e análogos):
$$F_Z^2=1-s_Z^2=4\,(u_I^2+u_Z^2)(u_X^2+u_Y^2),\qquad \Lambda_X=2(u_Iu_X+u_Yu_Z),\ \Lambda_Y=2(u_Iu_Y+u_Xu_Z),\ \Lambda_Z=2(u_Iu_Z+u_Xu_Y).$$
Logo $F_Z=2\lVert v\rVert\lVert w\rVert$ com $v=(u_I,u_Z)$, $w=(u_X,u_Y)$, e $\Lambda_X=2\langle v,w'\rangle$ com $w'=(u_X,u_Y)$ pareado a $v$ por $(u_I\leftrightarrow u_X,\ u_Z\leftrightarrow u_Y)$. Portanto, **identidade exata**:
$$\boxed{\Lambda_b=F_a\cos\alpha_{ab}}\qquad(b\ne a),$$
e $\Lambda_b\le F_a$ (H20, §7.30) é, neste modelo, **Cauchy–Schwarz**. A igualdade exige $v\parallel w'$.

**Folga de $B$.** $B-F_e(\mathrm{Petz})=\frac14\sum_{b}\bigl(\min_{a\ne b}F_a-\Lambda_b\bigr)$. Cada $\Lambda_b$ é limitado por **dois** $F_a$ ($a\ne b$), e as condições de alinhamento para saturar um e outro são **diferentes** (para $\Lambda_X$: $u_Iu_Y=u_Xu_Z$ com $F_Z$; $u_Iu_Z=u_Xu_Y$ com $F_Y$). $B$ usa o menor dos dois, então só é justa quando o alinhamento do menor vale; em geral perde $1-\cos\alpha$ naquele termo.

**H43 (declarada antes de rodar).** (i) $\max\lvert\Lambda_b-F_a\cos\alpha_{ab}\rvert<10^{-12}$ nos 6 pares $(b,a)$, 300 $p$ de Dirichlet (semente 1919); (ii) $B-F_e=0$ em $p=(\frac14,\frac14,\frac14,\frac14)$, $(1,0,0,0)$, $(\frac12,\frac12,0,0)$, $(0,0,\frac12,\frac12)$ e $>0$ em $p$ genérico.
**Resultado: confirmada.** (i) $7\times10^{-16}$. (ii) zero a $6\times10^{-17}$ nos quatro casos; genérico: mín $1{,}4\times10^{-4}$, média $0{,}026$, máx $0{,}126$ (300 $p$); $B-F_e$ calculado pela fórmula coincide com `fe_bound_three_paulis − F_e(Petz)` do código a $2{,}8\times10^{-16}$.

**Erro do caminho (para não repetir).** A primeira execução de (i) deu $0{,}72$: dois pares com $F_Y$ tinham o vetor $w$ trocado no **meu script** (ordem $(u_1,u_3)$ vs $(u_3,u_1)$). A identidade estava certa; o teste, não. Corrigi o pareamento, não o critério ($10^{-12}$).

**O que NÃO foi provado.** (a) A identidade vale na família $V_p$ ($k=1$, $\lvert E\rvert=2$); **não** mostrei nada para $\lvert E\rvert>2$ ou $k\ge2$, onde a folga $\approx0{,}12$ de Haar $d=1$ ($n\le8$) ainda não tem explicação. (b) Não há cota **melhor que $B$** (que use a complementaridade entre $F_X,F_Y,F_Z$): só entendi por que $B$ perde. (c) Os casos de folga zero são instâncias, não uma caracterização (não provei "$B=F_e\iff\ldots$"). (d) Nada disto é Lean.

### 7.49 H44/H45: o twirl de Petz em $k=3$ e a cota de otimalidade testada contra recuperações aleatórias (pré-registro)

**Escolha da linha, e por quê.** Entre as pendências da §7.47 (formalizar Uhlmann, $k\ge2$, cota com complementaridade, $n\to\infty$) e da §7.28 (H17), escolho **H17/H15 fora do regime em que foram testadas** ($k\le2$, $n_B=3$). Razões: (i) é barato e **falsificável**; (ii) a previsão decorre de **simetria** (grupo de Clifford normaliza Paulis), a categoria que, pela §7.47, acertou; (iii) a "cota de otimalidade" da §7.28 é só dedução no papel e **nunca foi confrontada com recuperações que não são Petz**. Crítica prévia honesta: H44 é uma extrapolação em $k$ e tem prior alto de passar; seu valor está em (a) tirar H17 do "$k\le2$" e (b) o **controle negativo** (sem Clifford tem que falhar) que mostra que o teste não é vacuoso.

**H44 (declarada antes de rodar).** Para circuitos Clifford (profundidade 150), com $(k,n_B,d)\in\{(3,3,2),(3,3,4),(2,4,2),(2,4,4)\}$ e 6 circuitos por tripla (sementes derivadas de `SEED=4401`): $\max_{ab}\lvert\Lambda_{ab}-\delta_{ab}\mathbf 1[P_a\in S^\perp]\rvert<10^{-8}$ e $\lvert F_e(\mathrm{Petz}\circ\mathcal N)-1/\lvert S\rvert\rvert<10^{-8}$. **Refutação:** qualquer circuito violando um dos dois. Sem exclusões. **Controle negativo (H44c):** Clifford perturbado por $\exp(-i\theta G)$, $\theta\in[0{,}2,0{,}6]$, $G$ hermitiano aleatório normalizado: espera-se $\max_{ab}\lvert\Lambda_{ab}-\text{previsto}\rvert>10^{-3}$ em **pelo menos 80%** dos 12 casos (se o teste não distingue, é vacuoso).

**H45 (declarada antes de rodar).** Em $(k,n_B,d)\in\{(1,3,1),(1,3,2),(2,3,2),(2,3,3)\}$, 4 circuitos Clifford cada, `optimal_recovery_fe` (Reimpell–Werner, 4 inícios, 3 deles **aleatórios**) devolve $F_e\le1/\lvert S\rvert+10^{-8}$ (a cota vale para **toda** recuperação, logo o limite inferior da otimização não pode excedê-la) e o melhor início atinge $\ge1/\lvert S\rvert-10^{-6}$ (atinge a cota). **Refutação:** qualquer excesso $>10^{-8}$ (refutaria a dedução do papel ou acusaria bug) ou, secundariamente, otimização que não chega a $1/\lvert S\rvert-10^{-6}$ (seria máximo local, não refutação da cota).

**Resultados (`experiments/petz_numerics/h44_h45.py`; testes `test_h44_*`, `test_h45_*`).**

* **H44: confirmada.** 24/24 circuitos Clifford: $\max\lvert\Lambda_{ab}-\text{previsto}\rvert=1{,}2\times10^{-14}$ e $\max\lvert F_e-1/\lvert S\rvert\rvert=1{,}2\times10^{-14}$. $\lvert S\rvert\in\{1,2,4,8,16\}$ ($\lvert S\rvert>1$ em 11/24; o resto é o caso trivial $F_e=1$, que **não** testa nada além de "sem vazamento ⇒ $\Lambda=\mathrm{id}$").
* **H44c (controle): passou.** 12/12 perturbados com erro $>10^{-3}$ (de $1{,}8\times10^{-3}$ a $0{,}40$): o teste distingue Clifford de não-Clifford.
* **H45: confirmada.** 16/16: $F_e^{\rm opt}-1/\lvert S\rvert\in[-8\times10^{-15},0]$; nenhum excesso. **Ressalva sobre o "atinge":** o primeiro início é Petz, que já vale $1/\lvert S\rvert$ (H44), então "atinge a cota" é trivial; o conteúdo da H45 é a **ausência de excesso** com 3 inícios aleatórios, em apenas 5/16 casos com $\lvert S\rvert>1$ ($\lvert S\rvert=2$: 4 casos, $4$: 1). Não rodei a otimização só com inícios aleatórios para ver se eles chegam a $1/\lvert S\rvert$ (poderia ser máximo local).

**O que NÃO foi provado.** (a) Nada **nesta seção** é teorema. **Atualização:** H17 foi provada depois, no papel (§7.50) e em Lean (§6.27–6.29). O que se sabia na época: H17 em $k\le3$ era **numérica** (e "$\Lambda=\mathrm{id}$ em $S^\perp$" não tem prova no papel; só tentei o esqueleto: $\mathcal N(\sigma)=\Pi/\operatorname{tr}\Pi$ projeção de estabilizador, $\mathcal R_{\rm Petz}(Y)=\frac{\operatorname{tr}\Pi}{l}V^\dagger(\Pi Y\Pi\otimes\mathbb 1)V$ e $VP=QV$ com $Q$ Pauli físico; falta a contabilidade de fases/cosets). (b) H45 testa a cota de otimalidade só como **limite inferior** da otimização (um excesso refutaria; ausência não prova). (c) $k\le3$, $n\le6$, circuitos Clifford de profundidade 150, não uniformes. (d) Não toquei nas pendências da §7.47 (Uhlmann em Lean, cota com complementaridade, $n\to\infty$). (e) Nenhum Lean novo; nenhum `sorry`/`axiom` adicionado.

### 7.50 Prova no papel de H17: $\mathrm{Petz}\circ\mathcal N=$ twirl sobre $S$ nos códigos HP–Clifford

`THEOREM` **no papel** (conferida numericamente nos passos L1–L2). **Formalizada em Lean (§6.25–§6.27) para a estrutura abstrata `StabIso`** e instanciada para HP–Clifford (§6.28–§6.31). Fecha a parte "genuinamente numérica" de H17 (§7.28) **para a família HP–Clifford** definida abaixo. Não vale para códigos arbitrários (em Haar, Petz não é ótimo, §7.47).

**Família.** $W$ Clifford em $n=k+n_B$ qubits; $V\lvert m\rangle=(W\otimes\mathbb 1_{R_e})(\lvert m\rangle\otimes\lvert\Phi\rangle_{BR_e})$, $R=D\otimes R_e$, $E=Z$, $l=2^k$, $e=\lvert E\rvert$. $\mathcal N(X)=\operatorname{Tr}_E(VXV^\dagger)$, $\mathcal N^\dagger(Y)=V^\dagger(Y\otimes\mathbb 1_E)V$.

**Fatos de estrutura (padrão, Clifford).** (F1) Para cada Pauli lógico $P_a$ existe um Pauli físico unitário $Q_a$ em $R\otimes E$ (sem parte em $R_e$) com $VP_a=Q_aV$. (F2) $VV^\dagger=\Pi_C=\frac1{\lvert G\rvert}\sum_{g\in G}g$, $G=W\langle X_BX_{R_e},Z_BZ_{R_e}\rangle W^\dagger$ (grupo estabilizador de sinal $+$; $\lvert G\rvert=4^{n_B}$) e $gV=V$ para $g\in G$. (F3) $S:=\{P_a:\exists\,O\text{ Pauli em }E,\ VP_a=(\mathbb 1\otimes O)V\}$; coincide com o $S$ da §7.24.1 (o elemento de $G$ que relacionaria os dois representantes tem parte em $R_e$ trivial, logo é $\mathbb 1$, pois só $g=\mathbb 1$ tem parte trivial em $R_e$). (F4) $G_R:=\{g\in G:g=g_R\otimes\mathbb 1_E\}$ (módulo fase).

**Lema L1 ($P\in S^\perp\Rightarrow$ existe $h$ só em $R$ com $VP=(h\otimes\mathbb 1)V$, $h$ Pauli unitário).** (i) $Q_P=W(P\otimes\mathbb 1_B)W^\dagger\otimes\mathbb 1_{R_e}$ comuta com todo $g=W(p_B)W^\dagger\otimes p_{R_e}$ (partes disjuntas antes de conjugar por $W$). (ii) O normalizador de $G$ no grupo de Paulis (mod fase) é $G\cdot\{Q_a\}$: tem $\lvert G^\perp\rvert=4^{k+2n_B}/4^{n_B}=4^{k+n_B}=\lvert G\rvert\,4^k$ elementos, e os $Q_a$ são distintos mod $G$ porque $Q_aQ_b\propto Q_{a+b}$ e $Q_c\in G\Rightarrow VP_c\propto V\Rightarrow c=0$. (Mesmo argumento: um Pauli $p$ com $pV=V$ está em $G$ com sinal $+$; isto fecha (F3).) Além disso $S$ é subgrupo: $VP_aP_b=(\mathbb 1\otimes O_aO_b)V$. (iii) Seja $q$ Pauli em $E$ com $\mathbb 1\otimes q$ comutando com $G$; então $\mathbb 1\otimes q\propto gQ_a$, e $(\mathbb 1\otimes q)V\propto gVP_a=VP_a$, logo $P_a\in S$ (F3). (iv) Então $Q_P^E$ comuta com todo tal $q$ ($[Q_P,\mathbb 1\otimes q]=[Q_P,gQ_a]=\omega(P,a)=0$ pois $P\in S^\perp$, $a\in S$), isto é, $Q_P^E\in(\operatorname{proj}_E G)^{\perp\perp}=\operatorname{proj}_E G$ (forma simplética não degenerada em $E$; $q\in(\operatorname{proj}_EG)^\perp\iff\mathbb 1\otimes q$ comuta com $G$). (v) Logo existe $g_0\in G$ com $(g_0)_E\propto Q_P^E$ e $h:=Q_Pg_0$ (a menos de fase) age só em $R$; $VP=Q_PV=Q_Pg_0V=(h\otimes\mathbb 1)V$. A recíproca (se $h$ existe então $P\in S^\perp$) não é usada; vale: $VPs=(h\otimes\mathbb 1)(\mathbb 1\otimes O)V=(\mathbb 1\otimes O)(h\otimes\mathbb 1)V=VsP$ e $V$ é isometria. $\square$

**Lema L2.** $\rho:=\mathcal N(\mathbb 1/l)=\Pi_R/\operatorname{tr}\Pi_R$ com $\Pi_R=\frac1{\lvert G_R\rvert}\sum_{g\in G_R}g_R$ projetor, $(\Pi_R\otimes\mathbb 1)V=V$, e $h$ de L1 comuta com $G_R$ (logo com $\rho$). *Prova.* $\operatorname{Tr}_E$ de um Pauli $g_R\otimes g_E$ é nulo salvo se $g_E\propto\mathbb 1$, então $l\rho=\operatorname{Tr}_E\Pi_C=\frac e{\lvert G\rvert}\sum_{G_R}g_R$. Para $g\in G_R$: $(gh\otimes\mathbb 1)V=gVP=VP=(hg\otimes\mathbb 1)V$; $gh=\pm hg$ e $V\ne0$ forçam $+$. $\square$

**Teorema.** Com $\sigma=\mathbb 1/l$ e $\mathcal R_{\rm Petz}(Y)=\sigma^{1/2}\mathcal N^\dagger(\rho^{-1/2}Y\rho^{-1/2})\sigma^{1/2}$ ($\rho^{-1/2}$ pseudo-inversa), $\Lambda=\mathcal R_{\rm Petz}\circ\mathcal N$ satisfaz $\Lambda(P)=P$ se $P\in S^\perp$ e $\Lambda(P)=0$ se $P\notin S^\perp$. Logo $\Lambda=\frac1{\lvert S\rvert}\sum_{s\in S}s(\cdot)s^\dagger$ (pois $\frac1{\lvert S\rvert}\sum_s sPs^\dagger=P\cdot\frac1{\lvert S\rvert}\sum_s(-1)^{\omega(s,P)}=\mathbf 1[P\in S^\perp]P$) e $F_e=\lvert S^\perp\rvert/4^k=1/\lvert S\rvert$ (via SD3 e $F_e=\frac1{4^k}\sum\Lambda_{aa}$).
*Prova.* ($P\in S^\perp$) $\mathcal N(P)=\operatorname{Tr}_E((h\otimes\mathbb 1)VV^\dagger)=h\,l\rho$ (L1). Então $\Lambda(P)=\frac1l V^\dagger(\rho^{-1/2}h\,l\rho\,\rho^{-1/2}\otimes\mathbb 1)V=V^\dagger(h\Pi_R\otimes\mathbb 1)V=V^\dagger(h\otimes\mathbb 1)V=V^\dagger VP=P$, usando $[h,\rho]=0$ (logo $[h,\rho^{-1/2}]=0$ e $\rho^{-1/2}\rho\rho^{-1/2}=\Pi_R$) e $(\Pi_R\otimes\mathbb 1)V=V$ (L2). ($P\notin S^\perp$) existe $s\in S$ anticomutante e o ambiente mede $s$: $\mathcal N=\mathcal N\circ\Delta_s$, $\Delta_s(P)=0$ (§7.28), então $\Lambda(P)=0$ para toda recuperação. $\square$

**Verificação numérica dos lemas (`/tests`: `test_h17_lemma_L1_*`).** Para $P_a$ rotulado por todos os $4^k$ Paulis em 6 códigos de `tests` ($n_B=3$; $(k,d)\in\{(1,1),(2,2),(2,3)\}$, 2 por par) e em 16 códigos do experimento exploratório, resolvo $(h\otimes\mathbb 1)V=VP$ por mínimos quadrados: $h$ existe ($\text{resíduo}<10^{-9}$) em **todos** os $P\in S^\perp$ e em **nenhum** $P\notin S^\perp$ (86 casos), e $\rho$ tem autovalores não nulos todos iguais (projetor normalizado). Isto confere L1/L2, **não** a prova inteira. Erro meu no caminho: a primeira rodada deu 16 falsos negativos por `pinv` com `rcond` padrão (valores singulares pequenos de $A$); com `rcond=1e-10` somem.

**O que NÃO foi provado.** (a) Só a família HP–Clifford (isometria vinda de $W$ Clifford + pares de Bell); nada para estabilizadores gerais com $\sigma\ne\mathbb 1/l$ nem para Haar. (b) (F1)–(F2) são exatos; fases e sinais foram tratados por "módulo fase" em (F3), (F4) e (ii)–(v); a prova é de **nível de esboço rigoroso**, não de Lean; (ii) (contagem do normalizador) e a dualidade simplética em $E$ são usadas como fatos padrão sem prova aqui. (c) ~~$F_e=\frac1{4^k}\sum_a\Lambda_{aa}$ não formalizada~~: formalizada (§6.22). (d) Pseudo-inversa: $\mathcal N(P)=h\,l\rho$ tem suporte em $\operatorname{supp}\rho$ (usado). (e) **Atualização:** a prova inteira está em Lean (§6.25–§6.28), sem contagem de $\lvert G^\perp\rvert$ (argumento operatorial); o texto acima é o roteiro no papel.

### 7.51 H46: a otimização só com inícios aleatórios chega a $1/\lvert S\rvert$? (pré-registro)

**Motivo.** Na §7.49 admiti que "atinge a cota" era trivial (o 1º início era Petz). H46 remove essa muleta. **H46 (declarada antes de rodar).** Em códigos HP–Clifford com $\lvert S\rvert>1$ (escolho, por varredura de sementes a partir de `4601`, os 4 primeiros com $\lvert S\rvert>1$ para cada $(k,n_B,d)\in\{(1,3,1),(2,3,2)\}$), `optimal_recovery_fe(..., petz_start=False, restarts=6, iters=400)` satisfaz (i) nunca $>1/\lvert S\rvert+10^{-8}$ e (ii) $\ge1/\lvert S\rvert-10^{-6}$ em pelo menos $75\%$ dos 8 códigos. **Refutação:** (i) violada refuta a cota/acusa bug; (ii) violada **não** refuta a cota, indica máximos locais (reportado como tal). Exclusões: nenhuma além do filtro $\lvert S\rvert>1$, declarado aqui.

**Resultado: confirmada (i) e (ii).** 8/8 códigos (sementes $4603,4605,4606,4607$ para $(1,3,1)$; $4602,4605,4607,4609$ para $(2,3,2)$): $F_e^{\rm opt}-1/\lvert S\rvert\in[-3{,}8\times10^{-15},-2{,}6\times10^{-15}]$, sem excesso, e **todos** chegam à cota partindo só de inícios aleatórios (sem máximo local observado).

**O que NÃO foi provado.** (a) **Todos os 8 têm $\lvert S\rvert=2$** (os únicos tamanhos $>1$ que a varredura achou primeiro); $\lvert S\rvert=4,8,\dots$ **não** foram testados aqui com início aleatório puro. (b) É limite inferior da otimização: ausência de excesso não prova a cota (a prova é a de §7.28). (c) $k\le2$, $n_B=3$. (d) Nada em Lean.

### 7.52 H47: $\mathrm{Petz}\circ\mathcal N$ coincide com o twirl como **canal** (Choi), não só no PTM (pré-registro)

**Motivo.** A §7.50 prova $\Lambda(P)=\mathbf 1[P\in S^\perp]P$ nos Paulis, o que por linearidade dá $\Lambda=$ twirl sobre $S$. Testes anteriores (H17) conferiram o PTM; H47 confere o **operador de Choi inteiro** (inclui coerências entre Paulis distintos), uma checagem independente da base de Pauli e do rótulo $S^\perp$. **H47 (declarada antes de rodar).** Em 12 códigos HP–Clifford com $(k,n_B,d)\in\{(1,3,1),(2,3,2),(2,3,3),(3,3,2)\}$, 3 sementes por tripla a partir de `4701` (sem filtrar $\lvert S\rvert$), $\max\lvert J(\mathcal R_{\rm Petz}\circ\mathcal N)-J(\tau_S)\rvert<10^{-8}$, onde $\tau_S(X)=\frac1{\lvert S\rvert}\sum_{s\in S}sXs^\dagger$ com $s$ construído a partir do **representante $O$ no ambiente** ($VP_s=(\mathbb 1\otimes O)V$, resolvendo $\mathrm{Tr}$ por mínimos quadrados), **sem** usar a lista de Paulis do código. **Refutação:** qualquer código $>10^{-8}$ (refuta a prova ou o teste).

**Resultado: confirmada.** 12/12 códigos, $\max\lvert J(\Lambda)-J(\tau_S)\rvert=9{,}1\times10^{-15}$. Subproduto: o $S$ **intrínseco** (calculado só de $V$, por mínimos quadrados) tem o mesmo tamanho que o $S$ canônico (lista de Paulis do tableau) nos 12 casos, o que confere numericamente (F3) da §7.50. $\lvert S\rvert>1$ em 5/12 ($2,2,4,8,4$); os 7 restantes são o caso trivial $\Lambda=\mathrm{id}$.

**O que NÃO foi provado.** (a) Confirma a conclusão da §7.50 em 12 instâncias, não a prova. (b) Só HP–Clifford, $k\le3$, $n_B=3$. (c) Que os tamanhos coincidem não prova que os **conjuntos** coincidem (a prova de (F3) está na §7.50; aqui só o tamanho foi comparado, e o Choi igual ao de $\tau_S$ com $S$ intrínseco é a evidência de conteúdo). (d) Nada em Lean.

### 7.53 H48: $\mathcal R_{\rm Petz,\sigma}\circ\mathcal N$ para $\sigma$ genérico é o twirl sobre $S$? (pré-registro)

`MODEL`. Até aqui (§7.50, §6.27–6.32) tudo vale para $\sigma=\mathbb 1/l$. Pergunta: para $\sigma$ **qualquer** (posto cheio), com $\mathcal R_\sigma(Y)=\sigma^{1/2}\mathcal N^\dagger(\mathcal N(\sigma)^{-1/2}Y\mathcal N(\sigma)^{-1/2})\sigma^{1/2}$ (Kraus $M_a=\sigma^{1/2}K_a^\dagger\mathcal N(\sigma)^{-1/2}$), a fidelidade de emaranhamento com entrada $\sigma$, $F_e(\sigma)=\sum_i\lvert\operatorname{Tr}(\sigma M_iK_c)\rvert^2$, coincide com a do twirl sobre $S$? **Hipótese H48:** $F_e(\sigma)=\frac1{\lvert S\rvert}\sum_{s\in S}\lvert\operatorname{Tr}(\sigma P_s)\rvert^2$ (para $\sigma=\mathbb 1/l$ dá $1/\lvert S\rvert$).

**Critério de refutação (fixado antes de rodar).** 8 códigos HP–Clifford ($(k,n_B,d)\in\{(2,3,2),(2,3,3),(3,3,2),(2,4,2)\}$, 2 sementes cada, circuito de profundidade 150), $\sigma$ = matriz de Wishart $GG^\dagger/\operatorname{Tr}$ de posto cheio (semente fixa), $\lvert S\rvert$ registrado. **H48 é refutada** se $\max\lvert F_e(\sigma)-F_{\rm pred}(\sigma)\rvert>10^{-8}$ em algum caso. Se for refutada, a generalização de §6.27 para $\sigma$ genérico **não é verdadeira nessa forma** e não há o que formalizar.

**Resultado (`h48` em `experiments/petz_numerics/h44_h45.py`; teste `test_h48_*`).** **H48 refutada.** Nos quatro casos com $\lvert S\rvert>1$ o erro é grande: $\lvert S\rvert=2$: $0{,}220$ e $0{,}113$; $\lvert S\rvert=4$: $0{,}143$ e $0{,}120$ (critério: $>10^{-8}$). Os quatro casos com $\lvert S\rvert=1$ dão erro $\sim10^{-14}$ (trivial: $F_e=1$ e $F_{\rm pred}=1$). Em todos os casos com $\lvert S\rvert>1$, $F_e(\sigma)>F_{\rm pred}(\sigma)$: com $\sigma$ não uniforme o Petz recupera **mais** do que o twirl uniforme sobre $S$ preveria (ex.: $0{,}736$ contra $0{,}517$).

**Interpretação (inferência, não testada).** A prova da §7.50 usa $\mathcal N(\mathbb 1/l)=\Pi_R/\operatorname{tr}\Pi_R$ (L2), isto é, que $\rho$ é projetor normalizado e $h$ comuta com ele; para $\sigma$ genérico $\mathcal N(\sigma)$ não é proporcional a um projetor e $\mathcal R_\sigma\circ\mathcal N$ deixa de ser o twirl por Paulis. Fórmula fechada para $F_e(\sigma)$: **não tinha** neste ponto; $\sigma\ne\mathbb 1/l$ ficou como limite declarado, **sem** formalização (o enunciado que se queria formalizar é falso). **Atualização:** para $S$ abeliano há fórmula verificada (§7.64), que explica a refutação (coerências entre setores).

**O que NÃO foi provado.** (a) Só 8 códigos, $k\le3$, $n_B\le4$, uma $\sigma$ por código (Wishart). (b) Refutei **uma** fórmula candidata; não classifiquei $F_e(\sigma)$. (c) Nada em Lean.

### 7.54 H49: cobertura ampliada e cota inferior $F_e(\sigma)\ge F_{\rm pred}(\sigma)$ (pré-registro)

`MODEL`. Resposta ao item (a) de §7.53 (“só 8 códigos, uma $\sigma$ por código”). Além de ampliar a cobertura, testo uma **conjectura nova**, motivada pela única regularidade vista em H48 ($F_e>F_{\rm pred}$ em 4/4 casos com $\lvert S\rvert>1$).

> **H49 (formulada antes de rodar).** Para todo código HP–Clifford e toda $\sigma$ de posto cheio, $F_e(\sigma)\ge F_{\rm pred}(\sigma)=\frac1{\lvert S\rvert}\sum_{s\in S}\lvert\operatorname{Tr}(\sigma P_s)\rvert^2$.

**Critério de refutação (fixado antes de rodar).** $\ge40$ códigos: $(k,n_B,d)\in\{(1,3,2),(2,3,2),(2,3,3),(3,3,2),(2,4,2),(2,4,3),(3,4,2),(3,5,2)\}$, 5 sementes cada, circuito de profundidade 150; para cada código, $5$ matrizes $\sigma$: Wishart de posto cheio com $G$ quadrada, Wishart com $G$ $l\times 2l$ (mais bem condicionada), diagonal aleatória na base computacional, $\mathbb 1/l$ perturbada por $10^{-1}$ e por $10^{-2}$ (Hermitiana, positiva). **H49 é refutada** se $F_e(\sigma)-F_{\rm pred}(\sigma)<-10^{-9}$ em algum par (código, $\sigma$) com $\lvert S\rvert>1$. Registro também a razão $F_e/F_{\rm pred}$ e o número de casos com $\lvert S\rvert>1$.

**Resultado (`h49` em `experiments/petz_numerics/h44_h45.py`, semente 4901; teste `test_h49_*`).** **H49 não foi refutada.** 200 pares (código, $\sigma$) em 40 códigos; 125 com $\lvert S\rvert>1$. Nesses 125: $\min(F_e-F_{\rm pred})=3{,}2\times10^{-6}>0$ (o mínimo ocorre nos $\sigma$ quase uniformes, perturbação $10^{-2}$); razão $F_e/F_{\rm pred}$: mín. $1{,}000006$, mediana $1{,}12$, máx. $1{,}74$. Em todos os 200 pares $\min(F_e-F_{\rm pred})=-1{,}2\times10^{-14}$ (ruído numérico, casos $\lvert S\rvert=1$). Também confirma H48 em escala maior: $F_e>F_{\rm pred}$ **estritamente** nos 125 casos.

**Leitura (inferência).** A desigualdade é estrita e a folga cresce com a distância de $\sigma$ a $\mathbb 1/l$; é compatível com “o Petz com $\sigma$ genérico recupera pelo menos o que o twirl prevê”, mas **não** é prova. Não há fórmula fechada para $F_e(\sigma)$.

**O que NÃO foi provado.** (a) H49 é conjectura numérica: 200 pares, $k\le3$, $n_B\le5$, circuitos aleatórios de profundidade 150, cinco famílias de $\sigma$ (nenhuma adversarial: não procurei $\sigma$ que minimize $F_e-F_{\rm pred}$). (b) Não provei a desigualdade nem a estrita; (c) a cobertura continua longe de “todos os Cliffords”; (d) nada em Lean.

### 7.55 H50: simetria de Pauli de $F_e(\sigma)$ (pré-registro)

`MODEL`. Tentativa de reduzir o item 1 (fórmula de $F_e(\sigma)$) a uma estrutura. Para $s\in S$, $VP_s=\mu Q\,V$ com $Q$ só em $E$ (§6.26), logo $\mathcal N(P_s\sigma P_s^\dagger)=\mathcal N(\sigma)$; para $a\in S^\perp$ (L1), $\mathcal N(P_a\sigma P_a^\dagger)=h\mathcal N(\sigma)h^\dagger$ com $h$ unitário em $R$. Isso sugere que $\mathcal R_\sigma\circ\mathcal N$ “carrega” essas simetrias.

> **H50 (formulada antes de rodar).** $F_e(\sigma)=F_e(P\sigma P^\dagger)$ para **todo** Pauli lógico $P\in\{I,X,Y,Z\}^{\otimes k}$ (não só $S\cup S^\perp$).

**Critério de refutação (fixado antes de rodar).** Os 40 códigos de §7.54 (mesmas sementes de código), uma $\sigma$ Wishart de posto cheio por código, todos os $4^k$ Paulis. **H50 é refutada** se $\lvert F_e(\sigma)-F_e(P\sigma P^\dagger)\rvert>10^{-9}$ em algum caso. Registro separadamente os $P\in S\cup S^\perp$ (onde há argumento) e os demais.

**Resultado (`h50`, semente 4901; teste `test_h50_*`).** **H50 não foi refutada.** 40 códigos × $4^k$ Paulis = 1300 casos ($520$ com $P\in S\cup S^\perp$, $780$ nos demais): $\max\lvert\Delta F_e\rvert=3{,}7\times10^{-15}$ e $2{,}4\times10^{-15}$, nenhum acima de $10^{-9}$. **Controle exploratório (não pré-registrado):** com $W$ unitário aleatório em vez de Pauli, $F_e(W\sigma W^\dagger)\ne F_e(\sigma)$ em $5/9$ casos (diferença até $0{,}08$); logo a invariância é específica do grupo de Pauli, não trivial. (Os $4/9$ restantes incluem $\lvert S\rvert=1$, onde $F_e=1$.)

**Leitura (inferência).** $F_e$ é constante nas órbitas de $\sigma$ sob conjugação pelo grupo de Pauli. Isso é uma restrição sobre a forma de $F_e$, **não** a determina: $F_e$ é não linear em $\sigma$ (o pinching $\mathbb E_P\,P\sigma P^\dagger=\mathbb 1/l$ não serve de resumo, senão $F_e(\sigma)$ seria $1/\lvert S\rvert$, que H48 refuta). A fórmula fechada geral continua **não encontrada**; para $S$ abeliano ela existe e foi verificada (§7.64).

**Prova no papel da simetria (H50 vira teorema para todo código covariante).** `THEOREM` **no papel** (revisão própria; **não formalizada em Lean**). *Hipótese:* $V:\mathbb C^l\to R\otimes E$ isometria com covariância $VP=\,Q_RQ_E\,V$ (a menos de fase) para o Pauli lógico $P$ considerado, com $Q_R,Q_E$ unitários em $R,E$ (é o que `StabIso` dá, §6.26, para **todo** $P$; vale para HP–Clifford). Seja $K_c=(\mathbb 1_R\otimes\langle c|)V$ e $\sigma$ qualquer estado de posto cheio, $\sigma'=P\sigma P^\dagger$.
(1) $\mathcal N(\sigma')=\operatorname{Tr}_E(Q_RQ_E\,V\sigma V^\dagger\,Q_E^\dagger Q_R^\dagger)=U\mathcal N(\sigma)U^\dagger$, $U:=Q_R$ (o traço em $E$ absorve $Q_E$). Logo $\mathcal N(\sigma')^{-1/2}=U\mathcal N(\sigma)^{-1/2}U^\dagger$ (também com pseudoinversa).
(2) $K_cP=\sum_dq_{cd}\,UK_d$, com $q_{cd}=\langle c|Q_E|d\rangle$ **unitária** (fase absorvida).
(3) Com $M_a=\sigma^{1/2}K_a^\dagger\mathcal N(\sigma)^{-1/2}$ e $M'_a$ análogo para $\sigma'$: usando (1) e (2) (e $\sigma'^{1/2}=P\sigma^{1/2}P^\dagger$), $M'_aK_c=P\big(\sum_{d,e}\bar q_{ad}\,q_{ce}\,M_dK_e\big)P^\dagger$.
(4) $\operatorname{Tr}(\sigma'M'_aK_c)=\sum_{d,e}\bar q_{ad}q_{ce}\operatorname{Tr}(\sigma M_dK_e)=(\bar q\,t\,q^{\mathsf T})_{ac}$, $t_{de}:=\operatorname{Tr}(\sigma M_dK_e)$. Como $q$ é unitária, $\sum_{a,c}\lvert(\bar qtq^{\mathsf T})_{ac}\rvert^2=\sum_{d,e}\lvert t_{de}\rvert^2$, isto é, $F_e(\sigma')=F_e(\sigma)$. $\square$
Isto **prova a H50 para todo Pauli e todo $\sigma$** (inclusive $P\in S\cup S^\perp$ e os demais) em qualquer código covariante, e **explica** os $10^{-15}$ da numérica. Não usa Clifford além da covariância.

**O que NÃO foi provado.** (a) A prova da simetria está **só no papel** (não em Lean: o Lean atual só trata $\sigma\propto\mathbb 1$ e o Petz com $\sigma$ genérico não está formalizado). (b) Não há fórmula fechada de $F_e(\sigma)$; o item 1 do resumo **segue aberto**. (c) Nada em Lean.

### 7.56 H51: cota $F_e\le B(V)$ para códigos HP **não** Clifford (pré-registro; item 3)

`MODEL`. Todo o resultado exato $F_e=1/\lvert S\rvert$ (§6.27–6.32) é para Clifford. Fora disso $S$ não existe. A cota de §7.30 (papel, $k=1$, estados puros) sugere uma generalização **sem** Clifford. Para $a\ne0$ seja $H_a$ o Pauli hermitiano, $\Pi_\pm=(\mathbb 1\pm H_a)/2$, $\rho_\pm^a=\mathcal N^c(\Pi_\pm)/\operatorname{Tr}(\Pi_\pm)$ e $F_a=F(\rho^a_+,\rho^a_-)$. Defino
$$B(V)=\frac1{4^k}\Big(1+\sum_{b\ne0}\ \min_{a:\ \langle a,b\rangle=1}F_a\Big).$$
Em Clifford exato $F_a\in\{0,1\}$ ($F_a=0\iff a\in S$) e $B(V)=\lvert S^\perp\rvert/4^k=1/\lvert S\rvert$ (SD3), isto é, $B$ reproduz a cota de §6.30.

> **H51 (formulada antes de rodar).** Para todo código HP (Clifford, Clifford dopado com porta não Clifford, Haar) e **toda** recuperação, em particular a de Petz com $\sigma=\mathbb 1/l$, vale $F_e\le B(V)$.

**Critério de refutação (fixado antes de rodar).** $(k,n_B,d)\in\{(1,3,2),(2,3,2),(2,4,2)\}$; para cada: 8 sementes por família: (i) Clifford profundidade 150, (ii) Clifford seguido de $e^{-i\theta Z_aZ_b}$ com $\theta\in\{0{,}2;0{,}5\}$ e par $(a,b)$ aleatório (não Clifford), (iii) Haar. Compara $F_e$(Petz) com $B(V)$. **H51 é refutada** se $F_e-B(V)>10^{-9}$ em algum caso. Registro a folga $B-F_e$ por família. **Atenção ao que isto testa:** a cota de §7.30 foi deduzida (papel) só para $k=1$ e estados *puros*; aqui uso $k\ge2$ e estados *mistos* $\Pi_\pm/\operatorname{Tr}$, então um teste que passa **não** é uma prova.

**Resultado (`h51`, semente 5101; teste `test_h51_*`).** **H51 não foi refutada.** 96 casos (3 tipos de $(k,n_B,d)$ × 8 sementes × 4 famílias): $\max(F_e-B)=1{,}1\times10^{-15}$. Por família (só casos não triviais, $F_e<1-10^{-6}$): Clifford 10/10 **saturam** ($B-F_e<10^{-14}$, como deve ser: $B=1/\lvert S\rvert$); Clifford dopado $\theta=0{,}2$: 10/11 saturam, um caso com folga $0{,}175$; $\theta=0{,}5$: 12/12 saturam (folga $\le7{,}5\times10^{-9}$); **Haar: 0/24 saturam**, folga $0{,}011$–$0{,}241$ (mediana $0{,}23$; $F_e$ mediana $0{,}735$).

**Ressalva importante sobre o “dopado”.** $e^{-i\theta Z_aZ_b}$ aplicado *depois* de $U$ é unitário em $R$ (ambos $a,b\in R$) ou em $E$ (ambos em $E$), e **não muda** $F_e$ do Petz; só um par com um qubit em $R$ e outro em $E$ altera algo. Logo a maioria dos “dopados” é Clifford disfarçado, e a saturação neles **não** é evidência de que $B$ é justa para códigos genuinamente não Clifford. O caso com folga $0{,}175$ é o único dopado realmente não trivial; o Haar é o único teste forte de “não Clifford genérico”, e aí a cota **não é justa** (folga ~$0{,}23$).

**Prova no papel de H51 (todo $k$, estados mistos, qualquer recuperação).** `THEOREM` **no papel**. *Hipótese:* $V:\mathbb C^l\to R\otimes E$ isometria ($l=2^k$), $\mathcal N=\operatorname{Tr}_E V\cdot V^\dagger$, $\mathcal N^c=\operatorname{Tr}_R V\cdot V^\dagger$, e $\mathcal R=\{M_m\}$ qualquer recuperação CP com $\sum_mM_m^\dagger M_m=\mathbb 1$ **no suporte de $\mathcal N$** (isto inclui o Petz e qualquer TP). $\Lambda=\mathcal R\circ\mathcal N$ tem Kraus $T_{(m,c)}=M_mK_c$, $K_c=(\mathbb 1_R\otimes\langle c|)V$. $\Lambda_{bb}:=\tfrac1l\operatorname{Tr}(P_b\Lambda(P_b))$ com $P_b$ Pauli **hermitiano**; $F_e=\tfrac1{l^2}\sum_b\Lambda_{bb}$ (§6.22; a identidade vale para todo $\Lambda$ CP, e TP no suporte só é usado para $\Lambda_{00}=1$).
**Passo 1.** Seja $P_a$ hermitiano com $\{P_a,P_b\}=0$, $\Pi_\pm=(\mathbb 1\pm P_a)/2$. Então $P_b\Pi_\pm P_b=\Pi_\mp$ e $P_b$ leva $\operatorname{ran}\Pi_+$ unitariamente em $\operatorname{ran}\Pi_-$. Tome $\{v_j\}_{j=1}^{l/2}$ ortonormal de $\operatorname{ran}\Pi_+$ e $w_j:=P_bv_j$ (base de $\operatorname{ran}\Pi_-$, $P_bw_j=v_j$).
**Passo 2.** $\operatorname{Tr}(P_b\Lambda(P_b))=\sum_i\operatorname{Tr}(P_bT_iP_bT_i^\dagger)$ ($i=(m,c)$) e $P_b=P_b\Pi_++P_b\Pi_-$. O primeiro termo: $\sum_i\operatorname{Tr}(P_bT_iP_b\Pi_+T_i^\dagger)=\sum_{i,j}\langle T_iv_j|P_b|T_iw_j\rangle$ (ciclicidade; $P_bv_j=w_j$). Defina $\lvert E_+\rangle=\sqrt{2/l}\sum_{i,j}\lvert i,j\rangle\otimes T_iv_j$ e $\lvert E_-\rangle=\sqrt{2/l}\sum_{i,j}\lvert i,j\rangle\otimes T_iw_j$ em $K\otimes\mathrm{ref}\otimes\mathcal H_{\rm out}$. O termo é $\tfrac l2\langle E_+|(\mathbb 1\otimes P_b)|E_-\rangle$. De forma análoga, o segundo termo ($\Pi_-$, com $v\leftrightarrow w$) é $\tfrac l2\langle E_-|(\mathbb 1\otimes P_b)|E_+\rangle$.
**Passo 3 (lema de purificação, §7.30).** $\lvert E_\pm\rangle$ purificam $\sigma'_\pm=\operatorname{Tr}_{\rm out}\lvert E_\pm\rangle\langle E_\pm\rvert$ no sistema $K\otimes\mathrm{ref}$ e $P_b$ age só em $\mathcal H_{\rm out}$ e é contração; logo $\lvert\langle E_\pm|(\mathbb 1\otimes P_b)|E_\mp\rangle\rvert\le F(\sigma'_+,\sigma'_-)$.
**Passo 4.** $F$ não diminui sob traço parcial: $F(\sigma'_+,\sigma'_-)\le F(\operatorname{Tr}_{\rm ref}\sigma'_+,\operatorname{Tr}_{\rm ref}\sigma'_-)$ e depois sobre o índice $m$ de Kraus da recuperação. Calculando: $\operatorname{Tr}_{\rm ref}$ dá $(i,i')\mapsto\tfrac2l\operatorname{Tr}(T_i\Pi_\pm T_{i'}^\dagger)$; tomando o traço sobre $m$ e usando $\sum_mM_m^\dagger M_m=\mathbb 1$ no suporte de $\mathcal N$ (onde vivem $K_c\Pi_\pm K_{c'}^\dagger$), sobra $\rho^a_\pm:=\mathcal N^c(\Pi_\pm)/\operatorname{Tr}\Pi_\pm$. Portanto $F(\sigma'_+,\sigma'_-)\le F(\rho^a_+,\rho^a_-)=F_a$.
**Conclusão.** $\operatorname{Re}\operatorname{Tr}(P_b\Lambda(P_b))\le\tfrac l2F_a+\tfrac l2F_a=l\,F_a$, logo $\Lambda_{bb}\le F_a$ para **todo** $a$ que anticomuta com $b$, isto é, $\Lambda_{bb}\le\min_{a:\langle a,b\rangle=1}F_a$ e, com $\Lambda_{00}=1$, $F_e\le B(V)$. $\square$ ($\operatorname{Tr}(P_b\Lambda(P_b))$ é real para $P_b$ hermitiano e $\Lambda$ CP hermiticidade-preservante.)
**Relação com §7.30.** É a mesma prova com $k$ qualquer e estados $\Pi_\pm/\operatorname{Tr}$ mistos (a purificação extra $\mathrm{ref}$ cuida do caráter misto).

**Revisão do Opus:** sem erro matemático (passos 1–4 e casos de borda conferidos); sugeriu trocar a letra do índice de Kraus da recuperação (feito: $m$) e notou que TP só é necessário para $\Lambda_{00}=1$ (incorporado). A convenção é $F=\lVert\sqrt\rho\sqrt\sigma\rVert_1$ (sem quadrado), a mesma do código (`_fid`).

**O que NÃO foi provado.** (a) ~~$F_e\le B(V)$ para $k\ge2$ e estados mistos não tem prova~~ **provado no papel acima** (para toda recuperação CP, não só Petz; **não** em Lean); a evidência numérica de H51 (96 casos, $k\le2$, $n\le6$) agora só confere a implementação. (b) A cota **satura em Clifford e também em algumas famílias não Clifford**: em $V_p$ (§7.48) com $p=(q,1-q,0,0)$ vale $B=F_e(\mathrm{Petz})=\frac14\big(1+2\sqrt{q(1-q)}\big)$ para todo $q$; para Haar é frouxa, e não há cota justa para códigos não Clifford genéricos. (c) Dopagem *genuína* (um qubit em $R$, outro em $E$) foi pouco amostrada (poucos casos). (d) Vazamento “geral” (canais não HP) não foi tocado. (e) Nada em Lean.

### 7.57 Simulador leve com scrambler realista, fase 1: circuito local com portas T (pré-registro H52–H54)

`MODEL`. Pedido: evoluir o brinquedo (Clifford + Bell perfeito) para referências mais realistas, com um simulador leve. **Fase 1** (esta): scrambler **local** (brickwork) com um número ajustável $\tau$ de portas $T$ (não Clifford) inseridas ao longo do circuito, não só no fim (§7.56 mostrou que uma porta em $R$ ou em $E$ depois de $U$ não muda $F_e$). Código: `experiments/bh_sim/bh_sim.py`. Fase 2 (SYK pequeno) fica para outro PR. **Limite declarado:** $n\le 8$ qubits; isto testa se os resultados de Clifford sobrevivem a scramblers mais realistas, **não** descreve um buraco negro astrofísico.

> **H52.** $F_e(\text{Petz})\le B(V)$ (H51, §7.56) em todos os circuitos locais com $T$. *Refutação:* $F_e-B>10^{-9}$ em qualquer caso.
> **H53.** A folga $B-F_e$ cresce com $\tau$: mediana em $\tau=0$ é $<10^{-9}$ (Clifford satura) e mediana em $\tau=16$ é $>0{,}05$. *Refutação:* qualquer uma das duas falha.
> **H54 (validação do simulador, não é física nova).** Brickwork de portas de 2 qubits Haar com profundidade $\ge2n$, $n=8$: a entropia média de von Neumann dos primeiros $t$ qubits de $U|0\rangle$ fica a $\le0{,}1$ bit do valor de Page $S_{\rm Page}(t)=\tfrac1{\ln2}\big(\sum_{j=2^{\,n-t}+1}^{2^{\,n}}\tfrac1j-\tfrac{2^t-1}{2^{\,n-t+1}}\big)$ ($t\le n/2$; simetria $t\leftrightarrow n-t$), para todo $t$. *Refutação:* desvio $>0{,}1$ bit em algum $t$ com $N=20$ amostras.

**Protocolo (fixado antes de rodar).** $(k,n_B,d)\in\{(1,4,2),(2,3,2)\}$; circuito: 8 camadas, cada uma com $H$/$S$ aleatórios por qubit e CNOT em brickwork; $\tau\in\{0,1,2,4,8,16\}$ portas $T$ em posições (camada, qubit) uniformes; 10 sementes por $(\text{caso},\tau)$ (semente base 5201). Mede-se $F_e$ do Petz $(\sigma=\mathbb 1/l)$ e $B(V)$.

**Resultado (`experiments/bh_sim/bh_sim.py`, testes `tests/test_bh_sim.py`).**
* **H54 (validação) não refutada:** $n=8$, $N=20$, profundidade $16$; desvio máximo da entropia média em relação a Page $=0{,}071$ bit (em $t=5$; $t=1,\dots,7$: $0{,}006;\,0{,}018;\,0{,}056;\,0{,}056;\,0{,}071;\,0{,}026;\,0{,}012$). As médias ficam **abaixo** de Page em todo $t$, como se espera de profundidade finita. O simulador reproduz a curva de Page.
* **H52 não refutada:** 120 casos, $\max(F_e-B)=4\times10^{-15}$ (reforça a H51 numa família não Clifford **local**).
* **H53 refutada.** Mediana de $B-F_e$: $0$ em $\tau=0$ (ok), mas em $\tau=16$ é $0$ para $(1,4,2)$ e $0{,}0093$ para $(2,3,2)$, não $>0{,}05$. Observação **exploratória** (não pré-registrada): a folga $>10^{-6}$ só aparece a partir de $\tau=4$ e em $5/20$, $4/20$ e $6/20$ dos casos para $\tau=4,8,16$ (máx. $0{,}28;\,0{,}40;\,0{,}37$), nunca para $\tau\le2$. Ou seja, $B$ continua **justa na maioria dos casos** locais com $T$ (diferente de Haar global, §7.56) e se solta em uma fração; o efeito é **por caso**, não na mediana. $F_e$ médio por $\tau=0,1,2,4,8,16$: $0{,}90;\,0{,}78;\,0{,}94;\,0{,}82;\,0{,}87;\,0{,}92$, **não monótono** (N=20 por ponto, desvio grande; não interpreto a tendência).

**O que NÃO foi provado.** (a) $n\le8$ qubits, profundidade 8 fixa para H52/H53 (não varrida), $N=10$ sementes por $(\text{caso},\tau)$ e apenas dois $(k,n_B,d)$. (b) A não monotonicidade de $F_e$ em $\tau$ pode ser ruído; não testei. (c) “Realista” aqui = circuito caótico local, **não** SYK nem gravidade; a fase 2 (Hamiltoniano) ainda não existe. (d) A curva de Page validada é a de um estado puro aleatório, **não** da evaporação com emissão por passos (`evaporation_step_V` não foi usada nesta fase). (e) Nada em Lean.

### 7.58 Simulador, fase 2: scrambler SYK pequeno (pré-registro H55–H56)

`MODEL`. Fase 2 do §7.57: o scrambler é a evolução $U(t)=e^{-iHt}$ de um Hamiltoniano **SYK$_4$** de $2n$ Majoranas ($n=k+n_B$ qubits, Jordan–Wigner): $H=\sum_{i<j<k<l}J_{ijkl}\chi_i\chi_j\chi_k\chi_l$, $J_{ijkl}\sim\mathcal N(0,\,3!/N^3)$ com $N=2n$ ($J=1$), $\{\chi_i,\chi_j\}=\delta_{ij}$. É o modelo-brinquedo padrão de buraco negro quântico caótico (diagonalização exata; $n=5$, $N=10$). **Limite declarado:** $N=10$ Majoranas é minúsculo; isto **não** é o limite de $N$ grande/gravitacional, só testa se o comportamento de Haar/Clifford aparece num scrambler com Hamiltoniano local-em-Majoranas.

> **H55.** $F_e(\text{Petz})\le B(V)$ (H51) em todo $t$ e instância SYK. *Refutação:* $F_e-B>10^{-9}$ em qualquer caso.
> **H56.** Em tempo tardio ($t=50$), $F_e$ médio de SYK fica a $\le0{,}1$ do $F_e$ médio de Haar para o mesmo $(k,n_B,d)$ (mesmo $N$ de amostras). *Refutação:* $\lvert\bar F_e^{\rm SYK}(50)-\bar F_e^{\rm Haar}\rvert>0{,}1$ em algum dos dois $(k,n_B,d)$.

**Protocolo (fixado antes de rodar).** $(k,n_B,d)\in\{(1,4,2),(2,3,2)\}$; $N=20$ instâncias SYK (semente base 5801) por caso; $t\in\{0;\,0{,}5;\,1;\,2;\,5;\,10;\,20;\,50\}$; $N=20$ unitárias de Haar (semente 5802) por caso como referência. Registro $\bar F_e(t)$, $\overline{B-F_e}(t)$ e desvio-padrão amostral.

**Resultado (`h55_h56` em `experiments/bh_sim/bh_sim.py`; testes `tests/test_bh_sim.py`).** Sanidade: as $2n$ matrizes de Majorana satisfazem $\{\chi_i,\chi_j\}=\delta_{ij}$ e $H$ é hermitiano (testado).
* **H55 não refutada:** 360 casos, $\max(F_e-B)=1{,}4\times10^{-15}$.
* **H56 não refutada:** em $t=50$, $\lvert\bar F_e^{\rm SYK}-\bar F_e^{\rm Haar}\rvert=0{,}002$ para $(1,4,2)$ ($0{,}949$ contra $0{,}951$) e $0{,}0056$ para $(2,3,2)$ ($0{,}739$ contra $0{,}734$); critério $0{,}1$.
* **Dinâmica de $\bar F_e(t)$** ($N=20$ instâncias; entre parênteses o desvio-padrão amostral) para $(2,3,2)$: $t=0$: $1{,}000$; $0{,}5$: $0{,}9998$; $1$: $0{,}997$; $2$: $0{,}963\,(0{,}007)$; $5$: $0{,}742\,(0{,}017)$; $10$: $0{,}734$; $20$: $0{,}734$; $50$: $0{,}739\,(0{,}023)$; Haar: $0{,}734\,(0{,}008)$. Para $(1,4,2)$: $1{,}000\to0{,}996$ ($t=2$) $\to0{,}961$ ($t=5$) $\to0{,}951$ (saturado a partir de $t\approx10$; Haar $0{,}951$). Ou seja, $F_e$ **cai** de $1$ e **satura no valor de Haar em $t\sim5$–$10$** (em unidades de $J=1$). A folga $\overline{B-F_e}$ vai de $0$ para $\approx0{,}22$ em $(2,3,2)$ e $\approx0{,}02$ em $(1,4,2)$, o mesmo que Haar: $B$ **é justa só enquanto o scrambler é quase trivial** e fica frouxa no regime caótico.

**Leitura (inferência).** Em $N=10$ Majoranas, o SYK$_4$ atinge estatística de Haar para $F_e$ num tempo $O(5)$; o resultado exato Clifford ($F_e=1/\lvert S\rvert$) não descreve o regime caótico, e a cota $B$ também não. Isso é consistente com a visão de que Clifford é um caso especial de simetria, não o regime físico. **Simetria a lembrar:** $H$ é quártico em Majoranas e conserva a paridade fermiônica, logo $U(t)$ é bloco-diagonal em dois setores e **não** é uma unitária de Haar no espaço todo; “estatística de Haar” aqui vale só para a média de $F_e$. Não testei se o tempo de saturação escala com $n$ (log $n$ de “scrambling time” seria a previsão; só tenho $n=5$).

**O que NÃO foi provado.** (a) $N=10$ Majoranas, $n=5$ qubits, só dois $(k,n_B,d)$, $N=20$ instâncias, $J=1$ fixo; nenhum limite de $N$ grande. (b) **Não** medi o tempo de scrambling nem seu escalonamento com $n$ (só dois valores de $(k,n_B)$ com mesmo $n$). (c) “Satura em Haar” é só a média de $F_e$ (e um desvio-padrão); não comparei distribuições nem espectro (não verifiquei estatística de níveis tipo GUE/GOE). (d) SYK é um modelo, não gravidade; a evaporação passo a passo (emissão contínua) ainda não foi simulada. (e) Nada em Lean.

### 7.59 Simulador, fase 3: evaporação passo a passo (pré-registro H57–H58)

`MODEL`. Fases 1–2 (§7.57–7.58) usavam **um** embaralhamento $U$ e emitiam $d$ qubits de uma vez. Agora a emissão é **passo a passo**: o diário $m$ ($k$ qubits) entra num buraco negro $B$ ($n_B$ qubits) já maximamente emaranhado com a radiação antiga $R_e$ (buraco “velho”, como em Hayden–Preskill, §6.28). Em cada etapa $s=0,\dots,d-1$: um SYK$_4$ de tempo $\tau$ (§7.58, instância nova por etapa) age nos $n-s$ qubits que restam, e o primeiro deles é emitido. O isométrico resultante é $V_d=\text{hp\_code\_from\_unitary}(U_d)$ com $U_d=\prod_{s<d}(\mathbb 1_{2^s}\otimes W_s)$, radiação coletada $R=R_e\otimes D_d$ e ambiente $E$ = qubits restantes. Mede-se $F_e(d)$ do Petz ($\sigma=\mathbb 1/l$) e $B(V_d)$ (§7.56). **Limite declarado:** $n\le7$ qubits; SYK$_4$ de $2m$ Majoranas em cada etapa; isto é um modelo de recuperação do diário, **não** de gravidade.

> **H57 (tempo de Hayden–Preskill).** Para $k=1$, $n_B\in\{3,4,5,6\}$, $\tau=2$: o menor $d$ com $\bar F_e(d)\ge0{,}99$ satisfaz $d^*\le k+3=4$ para todo $n_B$. *Refutação:* $d^*>4$ (ou $\bar F_e(4)<0{,}99$) para algum $n_B$ (média de $N=20$ instâncias).
> **H58 (passo a passo $\approx$ um só embaralhamento).** Com $\tau=2$ e $n_B=4$, $k=1$: $\lvert\bar F_e^{\rm passo}(d)-\bar F_e^{\rm Haar}(d)\rvert\le0{,}05$ para $d=1,\dots,4$, onde Haar é um $U$ de Haar em $n$ qubits (mesmo $d$, $N=20$). *Refutação:* desvio $>0{,}05$ em algum $d$.

**Protocolo (fixado antes de rodar).** $N=20$ instâncias por $(n_B,d)$ (semente 5901), Haar $N=20$ (semente 5902), $d\in\{1,\dots,5\}$. Registro $\bar F_e(d)$, desvio-padrão amostral e $\overline{B-F_e}$. Também registro, como controle, $\tau=0{,}5$ (não pré-registrado como hipótese).

**Resultado da rodada com $\tau\in\{2;0{,}5\}$ (executada; $1020$ casos, $\max(F_e-B)=-5\times10^{-12}$, sem violação de $B$).** **H58 refutada:** em $n_B=4$, $d=1$: passo a passo $\bar F_e=0{,}980$ contra Haar $0{,}766$ (desvio $0{,}21>0{,}05$); desvios $0{,}044;\,0{,}011;\,0{,}002$ para $d=2,3,4$ (só $d=1$ falha). **H57 passou, mas por razão trivial:** $\bar F_e(d)\ge0{,}99$ já em $d=2$ ($n_B=3,4,5,6$). **Meu erro de protocolo:** $\tau=2$ está **abaixo do tempo de scrambling** ($F_e\approx$ saturação só em $t\sim5$–$10$, §7.58): o diário ainda está (quase) no primeiro qubit emitido e “recuperar” é ler esse qubit; com $\tau=0{,}5$, $F_e=1{,}000$ (diário nunca embaralhado). Logo H57 **não** é evidência de recuperação física; a pergunta de verdade exige $\tau$ **pós-scrambling**.

**H59 (pré-registrada depois de ver o resultado acima, antes de rodar $\tau=10$; refaz H57/H58 num regime embaralhado).** Com $\tau=10$ por etapa, $k=1$, $N=20$ (sementes 5911/5912): (i) $\lvert\bar F_e^{\rm passo}(d)-\bar F_e^{\rm Haar}(d)\rvert\le0{,}05$ para $d=1,\dots,4$ em $n_B=4$; (ii) $\bar F_e(4)\ge0{,}99$ para $n_B\in\{3,4,5\}$. *Refutação:* qualquer uma falha.

**Resultado de H59 ($\tau=10$; `make bh-data`, dados em `experiments/bh_sim/results/h59.json`; 480 linhas; $\max(F_e-B)=-8\times10^{-6}$, sem violação de $B$).** $\bar F_e(d)$, $N=20$ instâncias por ponto (desvio-padrão amostral entre parênteses):

| $n_B$ | $d=1$ | $d=2$ | $d=3$ | $d=4$ | $d=5$ |
|---|---|---|---|---|---|
| 3 passo | 0,785 (0,031) | 0,950 (0,013) | 0,990 (0,006) | — | — |
| 4 passo | 0,767 (0,025) | 0,952 (0,008) | 0,988 (0,005) | 0,9976 (0,0016) | — |
| 4 Haar | 0,764 (0,009) | 0,952 (0,004) | 0,989 (0,003) | 0,9982 (0,0010) | — |
| 5 passo | 0,768 (0,010) | 0,953 (0,004) | 0,989 (0,002) | 0,9972 (0,0009) | 0,9995 (0,0003) |
| 5 Haar | 0,764 (0,004) | 0,950 (0,003) | 0,988 (0,001) | 0,9973 (0,0005) | 0,9994 (0,0002) |

* **H59 (i) não refutada:** em $n_B=4$, $\lvert\bar F_e^{\rm passo}-\bar F_e^{\rm Haar}\rvert=0{,}0026;\,0{,}0001;\,0{,}0009;\,0{,}0005$ para $d=1,\dots,4$ (critério $0{,}05$). Com scrambling completo por etapa, emitir um qubit por vez equivale (em $F_e$ médio) a um único Haar.
* **H59 (ii) mal definida para $n_B=3$:** $F_e(4)\ge0{,}99$ vale para $n_B=4$ ($0{,}9976$) e $5$ ($0{,}9972$); para $n_B=3$ ($n=4$) não existe $d=4$ com $d\le n-1$ (**meu erro de protocolo**) e em $d=3$ dá $0{,}9898$, a $2\times10^{-4}$ do limiar. Não refutada onde é testável; **inconclusiva** para $n_B=3$.
* **Observação exploratória (não pré-registrada).** $1-\bar F_e(d)$ para $n_B=4,5$: $0{,}23;\ 0{,}048;\ 0{,}011;\ 0{,}0027$: razão $\approx4$ por qubit emitido, **independente de $n_B$** (idem Haar). É a assinatura esperada de Hayden–Preskill (informação recuperada com $\sim k+O(1)$ qubits, erro $\sim4^{-d}$), mas só $k=1$ e $n\le6$; **não** estimei a lei de potência com barras de erro.
* **Lição de método.** A rodada $\tau\in\{2;0{,}5\}$ era “boa demais” justamente porque o diário ainda não tinha sido embaralhado; H57 e H58 mediam isso, não recuperação. O regime relevante é $\tau\gtrsim$ tempo de scrambling.
* **Operação.** Comando `make bh-data NBS="3 4 5" TAUS="10" N=20 OUT=data/bh_sim/x.json` (paralelo em CPU, uma semente por instância, resultado independente do número de processos; `data/bh_sim/` está no `.gitignore`). Opcional em GPU (`DEVICE=gpu` ou `auto`, via CuPy; `make gpu-setup`): constrói e diagonaliza o SYK na GPU, em processo único; os valores coincidem com os da CPU a $\sim 10^{-15}$ (RTX 4050, FP64: $1{,}5\times$ em $n=7$, $4\times$ em $n=8$ no `make bh-bench`; só compensa para $n$ grande). `make bh-data`/`make bh-scale` mostram barra de progresso com ETA e salvam um PNG ao lado do JSON ($F_e$ médio $\pm$ desvio-padrão com $N$ declarado; ajuste exponencial marcado como guia visual). $F_e$ é calculada sem diagonalizar a matriz $r\times r$: com $A=[K_1\cdots K_e]$, $\mathcal N(\mathbb 1/l)=AA^\dagger/l$ tem posto $\le el$, e basta diagonalizar a matriz de Gram $A^\dagger A$ (mesmo valor de `petz_kraus` + `entanglement_fidelity`, diferença $\lesssim 10^{-15}$; `make bh-scale` de 346 s para 15 s). Medido: com BLAS multi-thread por processo (4 processos $\times$ 4 threads) a mesma execução passou de 25 min sem terminar para **18 s** com `OMP_NUM_THREADS=1`.

**O que NÃO foi provado.** (a) $n\le6$ qubits, $k=1$, $N=20$, $\tau$ fixo por etapa (não varri $\tau$ entre scrambling parcial e total). (b) A lei $1-F_e\sim4^{-d}$ é observação, não ajuste nem prova. (c) “Buraco velho” = $n_B$ qubits **perfeitamente** emaranhados com $R_e$ (o mesmo Bell de HP); um buraco com emaranhamento parcial com a radiação antiga não foi simulado. (d) SYK por etapa, instância independente a cada passo (não um Hamiltoniano único contínuo). (e) $d$ limitado a $n-1$. (f) Nada em Lean.

### 7.60 Simulador, fase 4: quanto vale a radiação antiga? (pré-registro H60)

`MODEL`. Resposta ao item 1 das condições de §7.59 (decodificador usa $R_e$) e ao item (c) (buraco “velho” = Bell perfeito). Cada qubit de $B$ é emaranhado com um qubit de $R_e$ no estado $\cos\theta\lvert00\rangle+\sin\theta\lvert11\rangle$ ($\theta=\pi/4$: Bell, buraco velho; $\theta=0$: produto, buraco “jovem”, sem emaranhamento com a radiação antiga). Um embaralhamento SYK$_4$ $U$ ($\tau=10$, $n=k+n_B=5$ qubits, $k=1$, $n_B=4$) age em $(m,B)$; $D$ são os $d$ primeiros qubits de saída e $Z$ os restantes. Dois decodificadores, ambos Petz com $\sigma=\mathbb 1/l$: **com $R_e$** ($R=D\otimes R_e$, $E=Z$) e **sem $R_e$** ($R=D$, $E=Z\otimes R_e$, isto é, a radiação antiga é inacessível). Em $\theta=\pi/4$ o primeiro coincide com `hp_code_from_unitary` (testado).

> **H60.** (a) Sem $R_e$ e com $\theta=\pi/4$: $\bar F_e(d=2)\le0{,}6$ e a diferença para o caso com $R_e$ é $\ge0{,}3$ em $d=2$. (b) Com $R_e$, $d=2$ e $d=3$: $\bar F_e(\theta=0)<\bar F_e(\pi/8)<\bar F_e(\pi/4)$ (médias estritamente ordenadas). *Refutação:* qualquer uma falha.

**Protocolo (fixado antes de rodar).** $N=20$ instâncias SYK (semente 6001), $\theta\in\{0,\pi/8,\pi/4\}$, $d=1,\dots,5$, as duas decodificações. Registro $\bar F_e$ e desvio-padrão amostral. Limite declarado: $n=5$, $k=1$.

**Resultado (`h60` em `experiments/bh_sim/bh_sim.py`, $N=20$; $\bar F_e$ com desvio-padrão amostral).** **H60 não foi refutada.** Sanidade: em $\theta=\pi/4$, `hp_partial` coincide exatamente com `hp_code_from_unitary` e é isometria (testado).

| $\theta$ | decodificador | $d=1$ | $d=2$ | $d=3$ | $d=4$ | $d=5$ |
|---|---|---|---|---|---|---|
| $\pi/4$ (Bell) | com $R_e$ | 0,780 (0,018) | 0,954 (0,007) | 0,989 (0,003) | 0,998 (0,002) | 1 |
| $\pi/4$ | sem $R_e$ | 0,261 (0,007) | 0,270 (0,007) | 0,307 (0,008) | 0,453 (0,012) | 1 |
| $\pi/8$ | com $R_e$ | 0,549 (0,015) | 0,818 (0,018) | 0,946 (0,015) | 0,989 (0,008) | 1 |
| $\pi/8$ | sem $R_e$ | 0,268 (0,009) | 0,308 (0,018) | 0,441 (0,020) | 0,721 (0,018) | 1 |
| $0$ (jovem) | com = sem $R_e$ | 0,292 (0,020) | 0,417 (0,044) | 0,792 (0,057) | 0,959 (0,029) | 1 |

* (a) **Confirmada:** sem $R_e$ em $d=2$, $\bar F_e=0{,}270\le0{,}6$; diferença para com $R_e$: $0{,}684\ge0{,}3$.
* (b) **Confirmada:** $d=2$: $0{,}417<0{,}818<0{,}954$; $d=3$: $0{,}792<0{,}946<0{,}989$.
* **Leitura (inferência, $n=5$, $k=1$).** (i) **Buraco velho, com $R_e$:** recuperação quase completa com $d=2$–$3$ qubits. (ii) **Sem $R_e$:** $\bar F_e\approx0{,}26$–$0{,}31$ para $d\le3$, perto do valor de “chute” $1/4$ ($=1/l^2$ para $l=2$; é a referência de **não** recuperar nada), e só sobe quando $D$ já contém quase tudo ($d=4$: $0{,}45$; $d=5$ =tudo: $1$). Ou seja, **a recuperação rápida de HP depende de acesso à radiação antiga**. (iii) **Buraco jovem ($\theta=0$):** $\bar F_e$ sobe só depois de emitir mais da metade dos qubits ($d=3$: $0{,}79$; $d=4$: $0{,}96$), a mesma estrutura do tempo de Page. (iv) O emaranhamento parcial interpola de forma suave entre os dois extremos ($\theta=\pi/8$).

**O que NÃO foi provado.** (a) $n=5$ qubits, $k=1$, um $\tau=10$, $N=20$; o “tempo de Page” em (iii) é leitura de um só $n$ (não variei $n$ nem vi o cruzamento em $d\approx n/2$ com mais de um ponto). (b) “Sem $R_e$” trata $R_e$ como ambiente, que é a hipótese mais pessimista; acesso **parcial** à radiação antiga (alguns qubits de $R_e$) não foi simulado. (c) O decodificador Petz conhece $V$; complexidade do decodificador não foi tratada. (d) O valor $1/4$ como referência é aritmética, não medi um decodificador trivial. (e) Nada em Lean.

### 7.61 Simulador, fase 5: lei de escala de $1-F_e(d)$ (pré-registro H61)

`MODEL`. §7.59 viu, para $k=1$ e $n\le6$, que $1-\bar F_e(d)$ cai $\approx4\times$ por qubit emitido. Argumento heurístico (**não** é prova): para $U$ aleatório o erro de HP é $O(l^2/\lvert D\rvert^2)=O(4^{k}/4^{d})$, logo a razão por qubit é $4$ e o deslocamento por logical qubit é $+1$ em $d$.

> **H61.** SYK$_4$ ($\tau=10$, um embaralhamento, $N=16$ instâncias, semente 6101) nas configurações $(k,n_B)\in\{(1,6),(1,7),(2,5),(2,6)\}$ ($n=7,8$): (a) o ajuste linear de $\ln(1-\bar F_e)$ contra $d$ (usando os $d$ com $1-\bar F_e>3\times10^{-4}$ e pelo menos 3 pontos) tem inclinação $-b$ com $b\in[\ln4-0{,}15,\ \ln4+0{,}15]=[1{,}236;\,1{,}536]$ em **todas** as configurações; (b) o $d$ em que a reta ajustada cruza $1-F_e=0{,}01$ aumenta de $1{,}0\pm0{,}5$ ao passar de $k=1$ para $k=2$ (mesmo $n_B$: $(1,6)\to(2,6)$ e $(1,5)$ não existe; uso $(1,6)\to(2,6)$). *Refutação:* (a) ou (b) falha.

**Protocolo (fixado antes de rodar).** $d$ de 1 até o maior com $d+n_B\le11$ (memória: $\lvert R\rvert\le2^{11}$): $(1,6)$: $d\le5$; $(1,7)$: $d\le4$; $(2,5)$: $d\le6$; $(2,6)$: $d\le5$. Petz com $\sigma=\mathbb 1/l$, buraco velho (Bell, $\theta=\pi/4$), com $R_e$. Barras: desvio-padrão amostral entre instâncias.

**Resultado (`make bh-scale`; dados em `experiments/bh_sim/results/h61_scale.json`; 64 instâncias, 346 s em 4 CPUs).** **H61 não foi refutada.** $\bar F_e(d)$ (SYK$_4$, $\tau=10$, $N=16$; Bell; com $R_e$) e ajuste de $\ln(1-\bar F_e)$ contra $d$:

| $(k,n_B)$ | $\bar F_e(d=1,2,\dots)$ | $b$ (inclinação) | $d$ em $1-F_e=0{,}01$ |
|---|---|---|---|
| $(1,6)$ | 0,7668; 0,9521; 0,9884; 0,9973; 0,9993 | **1,449** | 3,13 |
| $(1,7)$ | 0,7673; 0,9519; 0,9885; 0,9971 | **1,457** | 3,12 |
| $(2,5)$ | 0,2400; 0,7326; 0,9400; 0,9854; 0,9964; 0,9993 | **1,408** | 4,22 |
| $(2,6)$ | 0,2401; 0,7325; 0,9406; 0,9855; 0,9964 | **1,361** | 4,29 |

* (a) **Confirmada:** $b\in\{1{,}449;\,1{,}457;\,1{,}408;\,1{,}361\}\subset[1{,}236;\,1{,}536]$ ($\ln4=1{,}386$).
* (b) **Confirmada:** de $(1,6)$ a $(2,6)$, o cruzamento em $1-F_e=0{,}01$ sobe $4{,}29-3{,}13=1{,}16\in[0{,}5;\,1{,}5]$.
* **Observações exploratórias.** (i) **Independência de $n_B$:** $(1,6)$ e $(1,7)$ coincidem a $\le5{,}3\times10^{-4}$ em todos os $d$ comuns ($(2,5)$ e $(2,6)$: $\le6{,}4\times10^{-4}$): $F_e$ depende de $(k,d)$ e **não** do tamanho do buraco antigo. (ii) $b$ fica um pouco acima de $\ln4$ para $k=1$ ($1{,}45$ contra $1{,}39$), consistente com correção de ordem superior em $d$ pequeno (o ajuste inclui $d=1$); **não** testei se é assintótico. Reamostrando as 16 instâncias (bootstrap, 4000 sorteios), $b=1{,}449\pm0{,}018$; $1{,}457\pm0{,}006$; $1{,}408\pm0{,}011$; $1{,}361\pm0{,}004$: três dos quatro diferem de $\ln4$ por mais de $3\sigma$, então $b$ é inclinação **efetiva** na janela de $d$ ajustada, não medida do expoente assintótico. (iii) O deslocamento $\approx+1$ por logical qubit é compatível com $1-F_e\sim4^{k-d}$, que é o **argumento heurístico** de acima; **não** é prova.

**Extensão exploratória $n=10$ (parcial, NÃO é a execução planejada; fora do pré-registro H61).** Rodei $(k,n_B)=(1,9)$ ($n=10$, $20$ Majoranas) com $d\le8$, mesma $\tau=10$, semente-base 6101 (comando equivalente: `make bh-scale CONFIGS="1:9" DMAX=8 RESUME=1 OUT=data/bh_sim/scale_n10.json`). **A execução foi interrompida de propósito:** o custo clássico cresce como $\sim4^n$ e não há computador quântico para simular isso de graça, então parei com o que havia (checkpoint `data/bh_sim/scale_n10.json.parcial.jsonl`, **sem** JSON final). O plano era rodar mais instâncias; **ficaram prontas só $N=34$ instâncias de $(1,9)$**. Figura: `data/bh_sim/scale_n10_parcial.png` (`make bh-plot KIND=scale-parcial JSON=data/bh_sim/scale_n10.json.parcial.jsonl`), com o aviso de execução incompleta **desenhado no próprio gráfico**.

| $d$ | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---|---|---|---|---|---|---|---|
| $1-\bar F_e$ | 0,234 | 0,0483 | 0,0117 | 0,0029 | $7{,}3\times10^{-4}$ | $1{,}9\times10^{-4}$ | $4{,}7\times10^{-5}$ | $1{,}1\times10^{-5}$ |

Ajuste (mesma regra de H61, $d=1$–$5$): $b=1{,}436$ (dentro de $[1{,}236;\,1{,}536]$) e cruzamento de $1-F_e=0{,}01$ em $d=3{,}14$, iguais aos de $(1,6)$ e $(1,7)$ (1,449/1,457 e 3,13/3,12): **mais uma indicação** de independência de $n_B$, e a reta segue sem curvar até $d=8$ ($\sim10^{-5}$). **Leitura (inferência):** é uma estimativa pequena, **sem** barra de erro em $b$, um só $(k,n_B)$, e **não** substitui nem altera o veredito de H61 (não refutada, acima).

**O que NÃO foi provado.** (a) $k\le2$, $n\le8$, uma só $\tau$; só SYK$_4$ com $N=14$–$16$ Majoranas; Bell perfeito; Petz com $\sigma=\mathbb 1/l$. (b) A lei $1-F_e\sim c\,4^{k-d}$ é ajuste a 3–5 pontos por configuração, com inclinação em faixa pré-registrada $\pm0{,}15$, **não** uma estimativa com erro; sem barra de erro no $b$ (propaguei só a média, sem bootstrap). (c) Não há argumento analítico, só a heurística $O(l^2/\lvert D\rvert^2)$ (Page/Haar). (d) Nada em Lean.

### 7.62 H62: a diagonal do PTM do Petz é o produto das fidelidades do ambiente? (pré-registro)

`MODEL`. Etapa C: procurar uma cota (ou fórmula) justa fora de Clifford. A cota $B(V)$ de §7.56 usa $\Lambda_{bb}\le\min_aF_a$ ($a$ anticomutando com $b$), que é frouxa em Haar. Em Clifford $F_a\in\{0,1\}$, então qualquer combinação $g(F_a,F_{a'})$ com $g(1,1)=1$ e $g=0$ se um dos dois é $0$ reproduz o caso exato; $\min$ e **produto** são dois candidatos. Para $k=1$ ($l=2$), $b\in\{X,Y,Z\}$ e os dois Paulis $a,a'$ que anticomutam com $b$ são os outros dois, $F_a=F(\rho^a_+,\rho^a_-)$ de §7.56.

> **H62.** Para $k=1$ e $\sigma=\mathbb 1/2$: $\Lambda_{bb}(\text{Petz})=F_a\,F_{a'}$ (produto das fidelidades dos dois Paulis que anticomutam com $b$), com erro $<10^{-6}$. *Refutação:* $\lvert\Lambda_{bb}-F_aF_{a'}\rvert>10^{-6}$ em qualquer dos casos.

**Protocolo (fixado antes de rodar).** $(k,n_B,d)\in\{(1,4,2),(1,4,3),(1,5,2)\}$; $N=20$ unitárias de Haar (semente 6201) e $N=20$ SYK$_4$ $\tau=10$ (semente 6202) por caso; $\Lambda_{bb}$ do PTM de `petz_ptm`, $F_a$ de `bound_B`. Registro $\max\lvert\Delta\rvert$ e, separadamente, $\max\lvert\Lambda_{bb}-\min(F_a,F_{a'})\rvert$ como comparação.

**Resultado (`h62` em `experiments/bh_sim/bh_sim.py`; $N=20$ por caso e família; $b$ percorre $X,Y,Z$).** **H62 refutada** como identidade: $\max\lvert\Lambda_{bb}-F_aF_{a'}\rvert$ vale $0{,}0051;\,0{,}0032$ (Haar; SYK) em $(1,4,2)$, $0{,}0010;\,0{,}0010$ em $(1,4,3)$ e $0{,}0040;\,0{,}0035$ em $(1,5,2)$ (critério $10^{-6}$). **Comparação exploratória (não pré-registrada como hipótese):** $\max\lvert\Lambda_{bb}-\min(F_a,F_{a'})\rvert$ é $0{,}039;\,0{,}038$ ($d=2$, $n_B=4$), $0{,}012;\,0{,}010$ ($d=3$) e $0{,}037;\,0{,}039$ ($n_B=5$): o produto fica **cerca de $8\times$ mais perto** de $\Lambda_{bb}$ do que o mínimo, em todos os 6 casos (Haar e SYK dão valores muito parecidos).

**Leitura (inferência).** O produto $F_aF_{a'}$ é uma **aproximação** boa (erro $\lesssim0{,}5\%$ em $\Lambda_{bb}$) e exata em Clifford, mas **não** é fórmula exata e eu não sei **de que lado** ele erra (não testei o sinal de $\Lambda_{bb}-F_aF_{a'}$), portanto **não** posso usá-lo como cota: uma cota justa fora de Clifford **continua não encontrada**.

**O que NÃO foi provado.** (a) Só $k=1$ ($l=2$), três $(n_B,d)$, 6 conjuntos de 20 instâncias; o produto para $k\ge2$ não tem análogo óbvio (um Pauli lógico anticomuta com muitos outros, e não há um “par” único). (b) Não testei sinal nem tendência do erro com $n$ ou $d$ (o erro cai de $d=2$ para $d=3$, mas só dois pontos). (c) Sem argumento analítico. (d) Nada em Lean.

### 7.63 H63: o produto das fidelidades para $k=2$ (pré-registro)

`MODEL`. Continuação de §7.62. Para $k=1$, os dois Paulis que anticomutam com $b$ são os "outros dois"; para $k=2$, $b\ne0$ anticomuta com $8$ dos $15$ Paulis não triviais. A generalização natural é $\Lambda_{bb}\approx\prod_{a:\langle a,b\rangle=1}F_a$ (produto sobre **todos** os anticomutantes), que se reduz ao de §7.62 em $k=1$ e a $\{0,1\}$ em Clifford. Comparo com $\min_a F_a$ (cota de §7.56, agora teorema no papel).

> **H63.** Para $k=2$ e $\sigma=\mathbb 1/4$: $\max_{b}\lvert\Lambda_{bb}(\text{Petz})-\prod_{a:\langle a,b\rangle=1}F_a\rvert<0{,}01$ em todos os casos. *Refutação:* $\ge0{,}01$ em qualquer caso. Como comparação (sem critério), registro o erro de $\min$ e da média geométrica.

**Protocolo (fixado antes de rodar).** $(k,n_B,d)\in\{(2,4,3),(2,4,4),(2,5,3)\}$; $N=20$ unitárias de Haar (semente 6301) e $N=20$ SYK$_4$ $\tau=10$ (semente 6302) por caso. $\Lambda_{bb}$ de `petz_ptm`, $F_a$ como em §7.56. Registro também o **sinal** de $\Lambda_{bb}-\prod F_a$ (fração de casos em que o produto é maior).

**Resultado (`h63` em `experiments/bh_sim/bh_sim.py`; $N=20$ por caso e família).** **H63 não foi refutada:** $\max\lvert\Lambda_{bb}-\prod F_a\rvert=0{,}0049;\,0{,}0065$ (Haar; SYK) em $(2,4,3)$; $0{,}0007;\,0{,}0012$ em $(2,4,4)$; $0{,}0039;\,0{,}0048$ em $(2,5,3)$ (critério $0{,}01$). Comparações (sem critério): erro máximo de $\min_aF_a$: $0{,}063;\,0{,}067$ / $0{,}017;\,0{,}019$ / $0{,}059;\,0{,}060$ e da média geométrica: $0{,}065;\,0{,}071$ / $0{,}019;\,0{,}020$ / $0{,}060;\,0{,}062$. O produto fica $\sim10\times$ mais perto de $\Lambda_{bb}$ que $\min$ ou a média geométrica.
**Sinal (exploratório).** O produto é **maior** que $\Lambda_{bb}$ em $77\%$–$100\%$ dos $b$ (por caso), mas **não sempre**: em $(2,4,4)$ Haar, $24\%$ dos $b$ têm $\Lambda_{bb}>\prod F_a$ (excesso máximo $5{,}8\times10^{-4}$); para $k=1$, $(1,4,2)$: $13\%$ (máx. $1{,}6\times10^{-3}$) e $(1,4,3)$: $43\%$ (máx. $8{,}8\times10^{-4}$). **O produto não é cota** (viola em até $\sim2\times10^{-3}$), mas é uma aproximação com erro absoluto $\lesssim0{,}007$ em $\Lambda_{bb}$ (quando $\Lambda\in[0,1]$).

**Leitura (inferência).** Nos regimes testados ($k\le2$, Haar e SYK), $\Lambda_{bb}\approx\prod_{a:\langle a,b\rangle=1}F_a$ a $\sim0{,}5\%$. Para a $F_e$: $F_e\approx\tfrac1{4^k}\big(1+\sum_{b\ne0}\prod_aF_a\big)$ é **estimativa** (não cota) mais justa que $B(V)$; não calculei seu erro em $F_e$.

**O que NÃO foi provado.** (a) $k\le2$, três $(n_B,d)$, $N=20$; sem argumento analítico. (b) O produto **não** é cota; **cota justa fora de Clifford continua aberta** (a prova de §7.56 dá $\min$, e $\min\ne$ valor). (c) Não testei $n$ maior, $k=3$, nem a tendência do erro com $d$. (d) Não medi o erro da estimativa de $F_e$ propriamente dita. (e) Nada em Lean.

### 7.64 H64: fórmula fechada de $F_e(\sigma)$ para $S$ abeliano e prova de H49 nesse caso (pré-registro)

`MODEL`. Ataque ao item "fórmula de $F_e(\sigma)$" por um **caso modelo** resolvível, antes de testar no código real. *Modelo (hipótese estrutural, ainda a ser verificada):* $S$ abeliano; $\mathcal H=\bigoplus_\chi\mathcal H_\chi$ pelos projetores conjuntos $\Pi_\chi$ dos $H_s$, $s\in S$ ($\lvert S\rvert$ setores); o ambiente aprende $\chi$ (estados de $E$ ortogonais) e $R$ carrega $\mathcal H_\chi$ por isometrias $U_\chi$ com **imagens ortogonais** em $R$. Então $K_\chi=U_\chi\Pi_\chi$, $\mathcal N(\sigma)=\sum_\chi U_\chi\sigma_\chi U_\chi^\dagger$ ($\sigma_\chi=\Pi_\chi\sigma\Pi_\chi$), $\mathcal N(\sigma)^{-1/2}=\sum_\chi U_\chi\sigma_\chi^{-1/2}U_\chi^\dagger$ (pseudoinversa) e $M_\chi K_{\chi'}=\delta_{\chi\chi'}\sigma^{1/2}\Pi_\chi\sigma_\chi^{-1/2}\Pi_\chi$. Logo, **sob o modelo**,
$$F_e(\sigma)=\sum_\chi\Big(\operatorname{Tr}\big[\sigma_\chi^{-1/2}\,\Pi_\chi\sigma^{3/2}\Pi_\chi\big]\Big)^2.$$
*Vários Kraus por setor.* Se o ambiente guarda também um estado fixo, $K_{\chi j}=\sqrt{p_j}\,U_{\chi j}\Pi_\chi$ com $\sum_jp_j=1$ e imagens ortogonais em $j$; cada setor contribui com $\sum_jp_j=1$ vezes o mesmo termo e a fórmula não muda.
**Prova de H49 sob o modelo.** $x\mapsto x^{3/2}$ é operador-convexa em $[0,\infty)$ com $f(0)=0$; pela desigualdade de Jensen para operadores (Hansen–Pedersen), $\Pi_\chi\sigma^{3/2}\Pi_\chi\ge(\Pi_\chi\sigma\Pi_\chi)^{3/2}=\sigma_\chi^{3/2}$ no suporte. Como $\sigma_\chi^{-1/2}\ge0$, $\operatorname{Tr}[\sigma_\chi^{-1/2}\Pi_\chi\sigma^{3/2}\Pi_\chi]\ge\operatorname{Tr}\sigma_\chi=p_\chi$. Assim $F_e(\sigma)\ge\sum_\chi p_\chi^2$, e, por Parseval em $\widehat S$, $\sum_\chi p_\chi^2=\frac1{\lvert S\rvert}\sum_{s\in S}\lvert\operatorname{Tr}(\sigma P_s)\rvert^2=F_{\rm pred}(\sigma)$ (todos os setores com o mesmo posto; $p_\chi=\operatorname{Tr}\Pi_\chi\sigma$). **Igualdade** sse $\Pi_\chi\sigma^{3/2}\Pi_\chi=\sigma_\chi^{3/2}$ para todo $\chi$, isto é, sse $\sigma$ é bloco-diagonal nos setores (o “só se” usa que $x^{3/2}$ é **estritamente** convexa; passo citado, não detalhado aqui). Isto **explica** por que H48 falhou ($F_e>F_{\rm pred}$ estrito com coerência entre setores) e é consistente com H49.

> **H64.** Em todo código HP–Clifford com $S$ abeliano e $\lvert S\rvert>1$, o $F_e(\sigma)$ real (Petz, `fe_sigma`) coincide com a fórmula acima, com erro $<10^{-8}$, para $\sigma$ Wishart de posto cheio. *Refutação:* erro $\ge10^{-8}$ em qualquer caso. (Se refutada, o modelo estrutural — setores com imagens ortogonais — é falso para HP–Clifford e a "prova de H49" só vale no modelo.)

**Protocolo (fixado antes de rodar).** Os 40 códigos de §7.54 (sementes de §7.54), restritos aos casos com $S$ abeliano e $\lvert S\rvert>1$; uma $\sigma$ Wishart quadrada por código (a primeira de `_sigmas`). Projetores $\Pi_\chi$ pela decomposição espectral de $\sum_sr_sH_s$ com $r_s$ aleatórios (agrupando autovalores); exijo que o número de setores seja $\lvert S\rvert$. Registro quantos casos são abelianos e o erro máximo.

**Resultado (`h64` em `experiments/petz_numerics/h44_h45.py`; teste `test_h64_*`).** **H64 não foi refutada.** Dos 25 casos com $\lvert S\rvert>1$ nos 40 códigos de §7.54, **17 têm $S$ abeliano** ($\lvert S\rvert=2$: 11 casos; $\lvert S\rvert=4$: 6 casos); em todos o número de setores é $\lvert S\rvert$ e **o erro máximo da fórmula é $6{,}9\times10^{-15}$** (contra $F_e(\sigma)$ real, que difere de $F_{\rm pred}$ por até $\sim0{,}3$ nesses casos). Os outros 8 casos têm $S$ **não abeliano** ($\lvert S\rvert=4$) e **estão fora do escopo da fórmula**: o erro dela ali é grande (exemplos de $F_e$ real contra fórmula: $0{,}422$ contra $0{,}729$; $0{,}358$ contra $0{,}646$), como esperado (o ambiente guarda qubits lógicos inteiros, não só um rótulo $\chi$).

**O que isto estabelece.** (i) **Para $S$ abeliano, $F_e(\sigma)$ de HP–Clifford é dado exatamente pela fórmula** (numericamente, 17 casos). (ii) **H49 é teorema no modelo** (prova acima, Jensen para operadores), e, como a fórmula vale nos casos de HP–Clifford abelianos testados, H49 vale nesses casos com a **igualdade sse $\sigma$ é bloco-diagonal**; isto também explica a refutação de H48 (a diferença $F_e-F_{\rm pred}$ vem das coerências entre setores).

**O que NÃO foi provado.** (a) **Que todo `StabIso` abeliano satisfaz o modelo** (em particular imagens ortogonais de $U_\chi$ em $R$): a fórmula bate em 17 códigos HP–Clifford, mas não demonstrei a estrutura a partir de `StabIso`; só sei que os estados de $E$ são ortogonais entre setores (de $VP_s=\mu Q_EV$), o que **não** implica imagens ortogonais em $R$. Logo H49 está **provada só no modelo**, e verificada (via H64) nos 17 casos, não demonstrada para todo código covariante. (b) **$S$ não abeliano:** sem fórmula; o análogo seria $F_e=\sum_\chi\lVert\operatorname{Tr}_2[(\mathbb 1\otimes\tau_\chi^{-1/2})\Pi_\chi\sigma^{3/2}\Pi_\chi]\rVert_{HS}^2$ ($\tau_\chi=\operatorname{Tr}_1\sigma_\chi$) **se** cada setor se fatora como $\mathcal H_1\otimes\mathcal H_2$ com $E$ guardando $\mathcal H_1$; isso é **conjectura derivada do mesmo modelo**, **não testada**. (c) $\sigma$ de uma só família (Wishart quadrada), $N=17$. (d) Nada em Lean; a prova usa Hansen–Pedersen (não formalizado aqui).

### 7.65 O Teorema 1 em dados: cegueira × recuperação × reconstrução (`fig11`)

`MODEL`. **Ilustração, não teste de hipótese** (não há H## nova). Objetivo: ver num só gráfico o que o Teorema 1 (§6) afirma e o que ele **não** afirma. O teorema é **exato**: $\varepsilon=0\Leftrightarrow$ recuperação e reconstrução exatas. A figura acrescenta o que é só evidência: o que acontece com $\varepsilon>0$ pequeno.

**Legenda.** $\varepsilon$ = defeito de Knill–Laflamme (`knill_laflamme_defect`, §6.12), a medida de "quão pouco cego é $E$"; $1-F_e(\mathcal R_{\mathrm{Petz}}\circ\mathcal N)$ = erro de recuperação do Petz com $\sigma=\mathbb 1/l$ (§6.8, §7.5); resíduo de reconstrução $=\max_{O\in\{X,Z\}}\max\big(\lVert(O_R\otimes\mathbb 1)V-VO\rVert,\ \lVert(O_R^\dagger\otimes\mathbb 1)V-VO^\dagger\rVert\big)$ com $O_R=\mathcal R^\dagger(O)$ (`reconstruction_residuals`, espelho de `reconstruction_of_blind`).

**Protocolo (sementes fixas, `fig_teorema_cego` em `experiments/figures/make_figures.py`).** Todos os códigos têm $l=2$ (um qubit lógico).

* Haar: $(r,e)\in\{(4,2),(4,4),(8,2),(8,4),(8,8),(16,4)\}$, 12 códigos por configuração ($N=72$), `default_rng(1101)`.
* $[[5,1,3]]$: todos os subconjuntos $E$ com $\lvert E\rvert=1,2,3$ (5, 10 e 10 cortes).
* $[[5,1,3]]$ perturbado: $V_t=\mathrm{qr}\big(V+t\,G/\lVert G\rVert\big)$, $G$ gaussiana complexa, $t$ em 17 valores log-espaçados de $10^{-8}$ a $1$, três cortes com $\lvert E\rvert=2$ ($N=51$).
* Valores $\le10^{-16}$ são desenhados na linha de base (zero numérico; $1-F_e$ perde precisão por cancelamento perto de $10^{-16}$).

**Resultado.** (i) $[[5,1,3]]$ com $\lvert E\rvert=1,2$: $\varepsilon$, $1-F_e$ e resíduo na linha de base, isto é, $\lesssim10^{-15}$. (ii) $\lvert E\rvert=3$ e todos os códigos de Haar: $\varepsilon\sim0{,}1$–$1$ e erros de ordem 1. (iii) Família perturbada: ajuste log–log em 11 pontos com $t\in[10^{-6},10^{-1}]$, corte de cauda $\lvert E\rvert=2$ (conferência separada, sem entrar na figura): inclinação $2{,}005$ para $1-F_e$ e $0{,}986$ para o resíduo, ou seja, $1-F_e\sim\varepsilon^2$ e resíduo $\sim\varepsilon$.

**O que isto estabelece.** Que os dois lados do teorema coincidem numericamente em $\varepsilon=0$ e que, numa família de perturbações, a degradação é contínua e suave.

**O que NÃO estabelece.** (a) A lei $1-F_e\sim\varepsilon^2$ e resíduo $\sim\varepsilon$ foi vista **numa família** (perturbações do $[[5,1,3]]$, corte de cauda), não em códigos genéricos, e não é teorema; as cotas provadas são as de §6.14–§6.17 (via dual, com fator $\sqrt{\lvert L\rvert}$), que são **mais frouxas**. (b) Os códigos de Haar com $l=2$ e $r,e$ pequenos só povoam $\varepsilon\sim0{,}1$–$1$; o regime de $\varepsilon$ pequeno vem só da perturbação. (c) Sem barras de erro: cada ponto é um código determinístico; $N$ só indica quantos códigos há. (d) Figura não é prova.

![Teorema 1 em dados](figuras/fig11_teorema_cego.png)

**Figura 11** (`docs/figuras/fig11_teorema_cego.png`). Eixos em escala log–log. (a) Erro de recuperação $1-F_e$ contra $\varepsilon$. (b) Resíduo de reconstrução de $X,Z$ contra $\varepsilon$. Verde: $[[5,1,3]]$ com $\lvert E\rvert\le2$ (cego); laranja: $\lvert E\rvert=3$; azul: Haar; rosa: $[[5,1,3]]$ perturbado.

## 8. Ligação entre as camadas

```text
Lean  (prova)                      Python  (modelo/numérica)
-----------------------------      --------------------------------------
PT*, CH*, BL*  (seções 3-4)   ──►  channel / complementary / defect
RC1–RC11      (seção 6)       ──►  exact_recovery_kraus  (mesma construção)
Teorema 1(2)⇒(1)              ──►  testes: 5 qubits e códigos cegos aleatórios
Petz P4 (Lean)             ──►  petz_kraus: F_e = 1 em código cego (testado)
                                   Haar: F_e < 1, cresce com dim R (modelo)
```

## 9. Índice de resultados

| ID | Resultado | Lean | Arquivo | Etiqueta |
|---|---|---|---|---|
| L0 | Lema 0 (fator tensorial) | `kron_one_eq_one_kron` | `Codes/KroneckerIdentidade.lean` | `THEOREM` |
| PT1–PT6 | traço parcial | `traceE_*`, `traceR_*`, `trace_traceR/E`, `trace_mul_traceR/E`, `*_kronecker`, `posSemidef_traceR` | `Quantum/PartialTrace.lean` | `THEOREM` |
| CH1–CH3 | ciclicidade, canal complementar, dualidade | `trace_conj_cyc`, `trace_mul_chanC`, `trace_mul_chan` | `Quantum/Channels.lean` | `THEOREM` |
| BL1–BL4 | complemento cego ⇔ KL, $\omega$ é estado | `dual_complement_eq_of_blind`, `knillLaflamme_of_blind`, `exists_blind_of_knillLaflamme`, `exists_blind_iff_knillLaflamme`, `blind_state` | `Quantum/Channels.lean` | `THEOREM` |
| BL5 | (3) ⇒ (2) | `blindComplement_of_reconstruction`, `blind_of_reconstruction` | `Codes/ReconstrucaoComplementoCego.lean`, `Quantum/Channels.lean` | `THEOREM` |
| RO1–RO4 | (2) ⇒ (3), Teorema 1 completo | `kron_one_mul_eq_iff`, `heisenberg_recovery_mul_kraus`, `reconstruction_of_blind`, `reconstruction_iff_blind` | `Quantum/Reconstruction.lean` | `THEOREM` |
| CV1–CV4 | (1) ⇒ (2), (1) ⇔ (2) | `eq_zero_of_sum_mul_conj`, `kraus_of_identity`, `recovery_scalar`, `dual_complement_eq_sum_kraus`, `knillLaflamme_of_recovery`, `exists_blind_of_recovery`, `recovery_iff_blind` | `Quantum/RecoveryConverse.lean` | `THEOREM` |
| RC1–RC11 | (2) ⇒ (1) e (3) ⇒ (1) | `chan_eq_sum_kraus`, `kraus_gram`, `kraus_gram_of_blind`, `exists_spectral`, `rot_gram`, `rot_sum`, `recM_mul`, `supp_*`, `recover_support`, `exists_recovery_of_gram`, `exact_recovery_of_blind`, `exact_recovery_of_reconstruction` | `Quantum/Recovery.lean` | `THEOREM` |
| PZ0, P1–P4 | pseudo-inversa, mapa de Petz, recuperação exata (cego) | `IsPinvSqrt.*`, `petz_eq`, `petz_tp`, `petz_fixes`, `rot_dual`, `petz_recovers_of_gram`, `petz_recovers_of_blind` | `Recovery/PinvSqrt.lean`, `Recovery/Petz.lean` | `THEOREM` |
| UN1–UN2, HA1–HA2 | unicidade módulo imagem; comparação com Harlow | `reconstruction_sub_mul_kraus`, `reconstruction_agree_on_range`, `harlowOp_reconstruction`, `harlow_agrees_with_recovery` | `Quantum/ReconstructionUnique.lean` | `THEOREM` |
| ST1–ST4 | teorema de estrutura (isometria parcial) e recíproca | `kraus_eq_sum_rot`, `harlowData_of_blind`, `blind_of_harlowData`, `structure_operator_reconstruction`, `structure_agrees_on_range` | `Quantum/HarlowStructure.lean` | `THEOREM` |
| FQ1–FQ6 | código [[5,1,3]]: isometria, cego para cauda de 1–2 qubits, recuperação, reconstrução, não cego para 3 | `fiveV_*`, `five_tail1/2`, `five_qubit_exact_recovery`, `five_qubit_reconstruction`, `five_tail3_not_blind` | `Codes/CincoQubits.lean` | `THEOREM` |
| AK0–AK3 | KL aproximado, fase 1 (Hilbert–Schmidt): adjunção, dualidade ε↔ε (também sem ω hermitiana), caso ε=0 | `defect_adjoint`, `approxBlind_iff_approxKL`, `approxBlind_iff_approxKL'`, `approxBlind_zero_iff` | `Quantum/ApproxBlind.lean` | `THEOREM` |
| EV0–EV4, ET1–ET3 | modelo discreto de evaporação: complemento evolui por Kraus, cegueira e recuperação persistem; linha do tempo do $[[5,1,3]]$ | `stepV_eq`, `chanC_step`, `blind_step`, `stepV_isometry`, `recovery_persists`, `five_qubit_timeline`, `five_qubit_recovery_timeline`, `emitU_isometry`, `stepV_fiveV` | `Quantum/Evaporation.lean`, `Codes/EvaporacaoCincoQubits.lean` | `THEOREM` |
| DR0–DR7 | recuperação aproximada pelo canal dual (HS; DR5/DR6 independem de $\lvert E\rvert $): $\lVert\mathcal N^\dagger\mathcal N-\tau\,\mathrm{id}\rVert\le(2S\varepsilon+\lvert E\rvert^2\varepsilon^2)$; caso exato $\mathcal N^\dagger\mathcal N=\tau\,\mathrm{id}$ | `dual_recovery_approx`, `dual_recovery_approx'`, `dual_recovery_approx_split`, `dual_tp_iff`, `dual_tp_card`, `dual_recovery_exact`, `dual_recovery_scaled`, `gram_eq_defect` | `Quantum/ApproxRecovery.lean` | `THEOREM` |
| EV-A | cegueira aproximada (HS) persiste sob emissão: $\varepsilon\mapsto\lvert E\rvert\varepsilon$, resíduo $\sum_j K_j\omega K_j^\dagger$ (cota grosseira) | `defectC_step`, `hsNorm_kraus_sum_le`, `sum_hsNorm_emitK_sq`, `approxBlind_step`, `approxBlind_step_sqrt` (constante $\sqrt{\lvert R'\rvert}$), `approxBlind_step_two` | `Quantum/ApproxEvaporation.lean` | `THEOREM` |
| TN1–TN5 | norma de traço por dualidade (sup sobre unitárias): desigualdade triangular, homogeneidade, definitude (**é norma**) e conversão HS→traço $\lVert A\rVert_1\le\sqrt n\lVert A\rVert_F$ | `traceNorm`, `norm_trace_mul_le_traceNorm`, `traceNorm_add_le`, `traceNorm_smul`, `traceNorm_eq_zero_iff`, `traceNorm_le_sqrt_card_mul_hsNorm` | `Quantum/TraceNorm.lean` | `THEOREM` |
| DT1–DT2 | recuperação aproximada em **norma de traço** pelo dual reescalado, com fator $\sqrt{\lvert L\rvert}$; caso exato | `dual_recovery_trace`, `dual_recovery_trace_exact` | `Quantum/ApproxRecoveryTrace.lean` | `THEOREM` |
| CP1–CP2 | completamento CPTP do dual escalado (Kraus explícita) e recuperação aproximada **por canal** em norma de traço, condicional em $\mathbb 1-cQ\succeq0$ | `exists_cptp_completion`, `approx_recovery_cptp_trace` | `Quantum/ApproxRecoveryCPTP.lean` | `THEOREM` (condicional) |
| EF1–EF6 | fidelidade de emaranhamento: produto tensorial, $F_e\le1$, desfasamento em $m$ setores ($\ge1/m$, $=1/m$ com postos iguais), apagamento $1/l^2$, desfasamento $\otimes$ apagamento $=1/(m\,l'^2)$ | `entFid_kron`, `entFid_le_one`, `one_div_card_le_entFid`, `entFid_dephase`, `entFid_erase`, `entFid_dephase_kron_erase` | `Quantum/EntanglementFidelity.lean` | `THEOREM` (aritmética dos canais-modelo; o valor para Petz em estabilizadores está na §6.27) |
| SD1–SD3 | dualidade simplética sobre $\mathbb F_2$: forma não degenerada, $\lvert S\rvert\cdot\lvert S^\perp\rvert=4^k$, $\lvert S^\perp\rvert/4^k=1/\lvert S\rvert$ | `sympForm_nondegenerate`, `card_mul_card_orthogonal`, `card_orthogonal_div` | `Codes/SymplecticDuality.lean` | `THEOREM` (só a contagem; a ponte para Petz é H17, em Lean na §6.27) |
| FP1–FP2 | $F_e$ via base com twirl: $\sum_a\operatorname{Tr}(B_a^\dagger\Lambda B_a)=c\,l^2F_e$; instância: unidades matriciais ($c=1$) | `sum_trace_conj_chan`, `entFid_eq_sum_trace_basis`, `matrixUnit_twirl`, `entFid_eq_sum_matrixUnits` | `Quantum/EntanglementPTM.lean` | `THEOREM` (abstrato, §6.21; instância de Pauli em FP3–FP4, §6.22) |
| FP3–FP4 | base de Pauli: $\sum_pP_p^\dagger XP_p=2^k\operatorname{Tr}(X)\mathbb 1$ e $F_e=\frac1{4^k}\sum_p\Lambda_{pp}$ | `sum_chi`, `pauli_twirl`, `entFid_eq_sum_pauli` | `Quantum/PauliBasis.lean` | `THEOREM` (§6.22) |
| FP5 | PTM = indicador de $S^\perp$ ⇒ $F_e=1/\lvert S\rvert$ (condicional em H17) | `entFid_eq_inv_card_of_ptm` | `Quantum/PauliBasis.lean` | `THEOREM` (condicional, §6.22; hipótese provada em H17-L) |
| PI1–PI3 | Petz fixa $P$ se $K_aP=hK_a$ ($h,P$ unitários): $h$ comuta com $\tau$ e $S$; suporte | `IsPinvSqrt.commute`, `proj_mul_kraus_s`, `petz_recovers_of_intertwine`, `petz_recovers_of_unitary_intertwine` | `Recovery/PetzIntertwine.lean` | `THEOREM` (§6.23) |
| PA1–PA6 | álgebra de Pauli: produto, unitariedade, comutação $(-1)^\omega$, traço, completude | `pauli_mul`, `pauli_unitary_left`, `pauli_comm`, `trace_pauli`, `pauli_complete` | `Quantum/PauliAlgebra.lean` | `THEOREM` (§6.24) |
| PE1–PE2 | Pauli físico $Q_g$ em $R\otimes E$ (produto, comutação); operador que (anti)comuta com todo Pauli é um Pauli | `Qm_mul`, `Qm_comm`, `pauli_eigen_char` | `Quantum/PhysPauli.lean`, `Quantum/PauliExpand.lean` | `THEOREM` (§6.25) |
| SI1–SI3 | `StabIso`: subespaços $G'$, $S$; Afirmação 1; L1 ($a\in S^\perp\Rightarrow$ unitário $h$ em $R$ com $K_cP_a=hK_c$) | `Gp`, `Ssub`, `claim1`, `exists_intertwine` | `Codes/StabilizerCode.lean` | `THEOREM` condicional a `StabIso` (§6.26) |
| H17-L | $\mathcal R(\mathcal N(P_a))=P_a\mathbf 1[a\in S^\perp]$ e $F_e=1/\lvert S\rvert $ para toda `StabIso` | `chan_pauli_eq_zero`, `petz_krausMap_pauli_of_mem`, `entFid_petz_stabIso` | `Codes/StabilizerFidelity.lean` | `THEOREM` condicional a `StabIso`; instância HP–Clifford na §6.28 |
| H17-HP | $F_e(\mathcal R_{\rm Petz}\circ\mathcal N)=1/\lvert S\rvert $ para $V=UV_0$, $V_0$ = Bell⊗identidade, $U$ unitária que leva Paulis em Paulis (HP–Clifford) | `StabIso.mapClifford`, `hpBase`, `entFid_hp_clifford` | `Codes/HPClifford.lean`, `Codes/HPBase.lean` | `THEOREM` (§6.28); $U$ concreto: §6.29 |
| H17-C | $F_e=1/\lvert S\rvert $ para qualquer Clifford $W$ (`IsCl`) e para todo circuito de $H$, $S$, CNOT; $H$, $S$, CNOT, permutações são Clifford unitários | `entFid_hp_cliffordN`, `entFid_hp_circuit`, `circMat_clifford`, `hGate_isCl`, `sGate_isCl`, `permMat_isCl` | `Codes/HPCliffordN.lean` | `THEOREM` (§6.29) |
| H17-OPT | nenhuma recuperação TP supera $F_e=1/\lvert S\rvert $ para `StabIso` (inclui HP–Clifford) | `entFid_le_inv_card`, `re_trace_le`, `krausMap_pauli_of_not_mem` | `Codes/StabilizerOptimal.lean` | `THEOREM` (§6.30) |
| H17-PHYS | forma física $V=(\mathbb 1_{R_e}\otimes W)(\lvert\Phi\rangle\otimes\lvert m\rangle)$: $F_e=1/\lvert S\rvert$ para $W$ Clifford em $(B,m)$ | `idKron_isCl`, `entFid_hp_physical` | `Codes/HPPhysical.lean` | `THEOREM` (§6.31) |
| H17-TP | Petz completado a canal TP tem $F_e=1/\lvert S\rvert$ exato | `tpPetz_tp`, `entFid_tpPetz` | `Codes/StabilizerPetzTP.lean` | `THEOREM` condicional a `StabIso` (§6.32) |
| SA0–SA1 | subálgebras: reconstruível ⇒ comuta com $V^\dagger(\mathbb 1\otimes y)V$ (ida, sem isometria); código de cópia clássica separa subálgebra de álgebra inteira (§6.33) | `commute_seenByE_of_reconstructible`, `copyCode_diagonal_reconstructible`, `copyCode_offdiagonal_not_reconstructible`, `copyCode_separates` | `Quantum/SubalgebraReconstruction.lean` | `THEOREM` (só a ida; a volta é `PENDENTE`) |
| — | forma de Harlow com $U$ unitária quando $\lvert L\rvert$ divide $\lvert R\rvert$ (falsa sem isso, §6.10), recuperação aproximada (Uhlmann, norma de traço), todos os $E$ com $\lvert E\rvert \le2$ (simetria), estabilizadores, versão aproximada, subálgebras (a volta $\Leftarrow$; ver SA0–SA1) | — | — | `PENDENTE` |
| H48 | $F_e(\sigma)$ do Petz com $\sigma$ genérico $\ne\frac1{\lvert S\rvert}\sum_{s\in S}\lvert\operatorname{Tr}(\sigma P_s)\rvert^2$: erro $0{,}11$–$0{,}22$ em 4/4 casos com $\lvert S\rvert>1$ (§7.53) | — | `experiments/petz_numerics/h44_h45.py` | refutada (numérico) |
| H49 | cota inferior $F_e(\sigma)\ge F_{\rm pred}(\sigma)$: 200 pares, 125 com $\lvert S\rvert>1$, folga mín. $3{,}2\times10^{-6}$ (§7.54); **provada no modelo de setores ortogonais ($S$ abeliano, §7.64)** | prova no papel (modelo) | `experiments/petz_numerics/h44_h45.py` | numérica + teorema no modelo |
| H50 | simetria $F_e(\sigma)=F_e(P\sigma P^\dagger)$ para todo Pauli lógico: 1300 casos, $\max\lvert\Delta\rvert=3{,}7\times10^{-15}$ (§7.55) | prova no papel (covariância) | `experiments/petz_numerics/h44_h45.py` | teorema (papel) + numérica |
| H51 | cota $F_e\le B(V)$ (todo código, toda recuperação): prova no papel revisada (§7.56); 96 casos numéricos, $\max(F_e-B)=1{,}1\times10^{-15}$; justa em Clifford, frouxa em Haar | — (papel) | `experiments/petz_numerics/h44_h45.py` | teorema (papel) + numérica |
| H52–H54 | simulador fase 1: $F_e\le B$ em circuitos locais com $T$ (120 casos, $4\times10^{-15}$); H53 (folga cresce com $\tau$) refutada; Page validada ($\le0{,}071$ bit) (§7.57) | — | `experiments/bh_sim/bh_sim.py` | H52, H54 não refutadas; H53 refutada |
| H55–H56 | simulador fase 2: $F_e\le B$ em SYK$_4$ ($N=10$ Majoranas; 360 casos, $1{,}4\times10^{-15}$); $F_e(t\!=\!50)$ = Haar a $\le0{,}006$ (§7.58) | — | `experiments/bh_sim/bh_sim.py` | não refutadas |
| H57–H59 | evaporação passo a passo: H58 (τ=2) refutada e H57 trivial; H59 (τ=10): passo a passo = Haar a $\le0{,}003$; $1-F_e\sim4^{-d}$ (§7.59) | — | `experiments/bh_sim/bh_sim.py`, `bh_run.py` | H59(i) não refutada; (ii) inconclusiva em $n_B=3$ |
| H60 | valor da radiação antiga: sem $R_e$ em $d=2$ $F_e=0{,}27$ contra $0{,}95$ com; ordem em $\theta$ confirmada (§7.60) | — | `experiments/bh_sim/bh_sim.py` | não refutada |
| H61 | lei de escala $1-F_e\sim4^{k-d}$ (SYK $n=7,8$): $b=1{,}36$–$1{,}46$, deslocamento por $k$ $=1{,}16$ (§7.61) | — | `experiments/bh_sim/bh_scale.py` | não refutada |
| H62 | $\Lambda_{bb}=F_aF_{a'}$ ($k=1$): refutada (erro $\le0{,}005$); produto $\sim8\times$ mais perto de $\Lambda_{bb}$ que o mínimo (§7.62) | — | `experiments/bh_sim/bh_sim.py` | refutada (aproximação boa) |
| H63 | $\Lambda_{bb}\approx\prod_aF_a$ ($k=2$): erro $\le0{,}0065$; produto $\sim10\times$ melhor que $\min$; não é cota (§7.63) | — | `experiments/bh_sim/bh_sim.py` | não refutada (aproximação) |
| H64 (e H49 no modelo) | fórmula $F_e(\sigma)=\sum_\chi(\operatorname{Tr}[\sigma_\chi^{-1/2}\Pi_\chi\sigma^{3/2}\Pi_\chi])^2$, $S$ abeliano: erro $\le7\times10^{-15}$ em 17 casos; H49 provada no modelo (Jensen operatorial), igualdade sse $\sigma$ bloco-diagonal (§7.64) | prova no papel (modelo) | `experiments/petz_numerics/h44_h45.py` | teorema no modelo + numérica |
| fig11 | Teorema 1 em dados: $\varepsilon$ (KL) × $1-F_e$ (Petz) × resíduo de reconstrução; $\varepsilon=0\Rightarrow$ erro $\lesssim10^{-15}$; perturbações: $1-F_e\sim\varepsilon^{2{,}0}$, resíduo $\sim\varepsilon^{1{,}0}$ numa família (§7.65) | — | `experiments/figures/make_figures.py::fig_teorema_cego` | numérico (ilustração; sem H##) |
| H43 | em $V_p$ ($k=1$, $\lvert E\rvert=2$): $\Lambda_b=F_a\cos\alpha_{ab}$ (Cauchy–Schwarz, $7\times10^{-16}$); folga $B-F_e=\frac14\sum_b(\min_{a\ne b}F_a-\Lambda_b)$, zero em uniforme/puro/$(\frac12,\frac12,0,0)$, média $0{,}026$ genérica (§7.48) | — | `experiments/petz_numerics/recovery.py` | dedução no papel + numérico (confirmada) |
| H41/H42 | gradiente de $F^2$ em $\omega=\mathbb 1/e$: H41 ($\gamma\propto e^{-0{,}5}$) refutada ($+1{,}49$); H42 ($\kappa$ constante em $e$, $d=2$) refutada (17%); $\kappa\approx0{,}078$ ($d=1$) vs $0{,}013$ ($d=2$) (§7.46) | — | `experiments/petz_numerics/recovery.py` | refutadas (numérico) |
| H40 | cota inferior fechada $F_e^{\rm ótimo}\ge(\sum\sqrt{\lambda_i})^2/(le)$ ($\lambda_i$ de $J_c$), erro $\approx5\times10^{-3}$ plano em $n=4,6$ (Haar $k=1$ $d=1$) (§7.45) | — | `experiments/petz_numerics/recovery.py` | dedução no papel (cond. a (B)) + numérico |
| H39 | ótimo$-$Petz $\approx7{,}5$–$7{,}8\times10^{-4}$ em $n=6,7$ (Haar $k=1$ $d=1$), plano em $n$ (§7.44) | — | `experiments/petz_numerics/recovery.py` | numérico, hipótese não refutada |
| H38 | folga $B-F_e(\mathrm{Petz})$ e $F_e(\mathrm{Petz})\approx0{,}765$ estáveis até $n=8$ (Haar, $k=1$, $d=1$): $0{,}1234\to0{,}1245\to0{,}1259$ — H38 refutada por $0{,}0005$ (limite apertado), plano substantivamente (§7.43) | — | `experiments/petz_numerics/recovery.py` | numérico, refutada por margem mínima |
| H36/H37 | $\varphi$ (fração de $g_1$ recuperada por Petz): Haar concentrado ($0{,}86\pm0{,}03$, $d=1$; $0{,}98$, $d=2$), mas Clifford perturbado varia ($0{,}89\pm0{,}20$): constância em Haar é concentração de medida (§7.42) | — | `experiments/petz_numerics/recovery.py` | numérico; H37 prevista e confirmada |
| H35/H35b | $g_1=F^2(\omega^*)-F^2(\sigma_E)\propto\delta^2$ entre códigos — **refutadas** (inclinação 1,68 e 1,66); dentro de um código $\propto t^2$ (inclinação 1,97–1,99) (§7.41) | — | `experiments/petz_numerics/recovery.py` | refutadas (numérico); escala local confirmada |
| H33/H34 | H33 ($F_e$(Petz) $=F^2$ em $\omega=\sigma_E$) **refutada**; H34: $F_e$ ótima $=\max_\omega F(J_c,\mathbb 1/l\otimes\omega)^2$ (21 códigos, $7\times10^{-9}$; prova por Uhlmann); H31 deduzida no papel: $F_e(\mathrm{Petz})=\frac14(\sum\sqrt{p_j})^2$ ótimo em $V_p$ (§7.40) | — | `experiments/petz_numerics/recovery.py` | dedução no papel (Opus) + numérico |
| H31/H32 | $k=1$, $\lvert E\rvert=2$ ≡ canal de Pauli com $p$ de $M$ (redução de papel, §7.39); Petz ótimo na família (104 $p$, gap $\le1{,}3\times10^{-15}$); Haar $\equiv V_p$ ($2\times10^{-15}$) | — | `experiments/petz_numerics/recovery.py` | dedução de papel + numérico; H31 conjectura |
| H30 | Petz exatamente ótimo se $\lvert E\rvert\le\lvert L\rvert$ — **refutada** ($k=2$: $\lvert E\rvert=4$ tem gap $\sim10^{-4}$); o zero de H29 é só de $k=1$ (§7.38) | — | `experiments/petz_numerics/recovery.py` | refutada (numérica) |
| H28/H29 | H28 (gap ótimo$-$Petz ∝ $(\lvert R\rvert/\lvert E\rvert)^{-4}$) **refutada**; H29: Petz exatamente ótimo se $\lvert E\rvert=2$ (24 códigos, gap $\le2\times10^{-15}$), $k=1$ (§7.37) | — | `experiments/petz_numerics/recovery.py` | H28 refutada; H29 numérica, não provada |
| H27 | ótimo$-$Petz cresce com a dispersão espectral $q$ de $\sigma_+$ — **refutada** ($\rho=-0{,}69$; não monótona) (§7.36) | — | `experiments/petz_numerics/recovery.py` | refutada (numérica) |
| H25/H26 | H25 (comutador $[\sigma_+,\sigma_-]$ explica ótimo$-$Petz) **refutada** (≡0); H26: $F=\sum\sqrt{\lambda_i(2/\lvert E\rvert-\lambda_i)}$ no modelo HP (§7.35) | — | `experiments/petz_numerics/recovery.py` | refutada / dedução no papel |
| H24 | $F_e$ ótima (limite inferior, Reimpell–Werner) $-$ $F_e$(Petz) $\approx6\times10^{-4}$ em Haar $d=1$; $B$ frouxa por $0{,}11$ (§7.34) | — | `experiments/petz_numerics/recovery.py` | numérico, hipótese não refutada |
| H23 | folga $B-F_e(\mathrm{Petz})$ em Haar ($k=1$, $n_B=3$) em função de $d$: nula em $d=0$ ($F_e=B=\frac14$), pico em $d=1$ ($0{,}12$), $0{,}018$ em $d=2$, $0{,}002$ em $d=3$ (§7.33) | — | `experiments/petz_numerics/recovery.py` | numérico, hipótese não refutada |
| H22 | folga $B-F_e(\mathrm{Petz})$ em Haar ($k=1$): estabiliza em $n_B$ ($d=1\approx0{,}12$, $d=2\approx0{,}024$) (§7.32) | — | `experiments/petz_numerics/recovery.py` | numérico, hipótese não refutada |
| H21 | $F_e(\mathcal R\circ\mathcal N)\le\frac14(1+\sum_b\min_{a\perp b}F_a)$, $k=1$; saturada em Clifford, folga $\le0{,}032$ para Petz (§7.31) | — | `experiments/petz_numerics/recovery.py` | dedução no papel + numérico |
| H20 | $\lVert\Lambda(\lvert +\rangle\langle-\rvert )\rVert_1\le F(\sigma_+,\sigma_-)$ e $\Lambda_{bb}\le F$ para **toda** recuperação ($k=1$): dedução no papel (lema de purificações + monotonia de $F$), revisada pelo Opus; 960+960 checagens numéricas (§7.30) | — | `experiments/petz_numerics/recovery.py` | dedução no papel (não Lean) |
| H18 | cota $\Lambda_{bb}\le F(\sigma_+,\sigma_-)$ em códigos aproximados ($k=1$; 1944 pares sem violação; satura em Clifford) (§7.29) | — | `experiments/petz_numerics/recovery.py` | numérico, conjectura |
| H44/H45 | $\Lambda_{\rm Petz}$ = projeção em $S^\perp$ também em $k=3$ (24/24) e $F_e^{\rm opt}\le1/\lvert S\rvert$ vs. recuperações aleatórias (16/16); controle não-Clifford falha (12/12) (§7.49) | — | `experiments/petz_numerics/h44_h45.py` | numérico, conjectura |
| H46 | otimização só com inícios aleatórios chega a $1/\lvert S\rvert$ sem excedê-lo (8/8, todos $\lvert S\rvert=2$) (§7.51) | — | `experiments/petz_numerics/h44_h45.py::h46` | numérico |
| H47 | $\mathrm{Petz}\circ\mathcal N=\tau_S$ como canal (Choi, $S$ intrínseco), 12/12 (§7.52) | — | `experiments/petz_numerics/h44_h45.py::h47` | numérico (confere §7.50) |
| H17 (prova) | $\mathrm{Petz}\circ\mathcal N=$ twirl sobre $S$ em HP–Clifford (lemas L1–L2, §7.50) | **formalizada**: ver H17-L … H17-TP acima (§6.25–§6.32) | `tests/test_recovery.py::test_h17_lemma_L1_*` (confere L1/L2 numericamente) | `THEOREM` (Lean) |
| N1–N9 | Page, Hayden–Preskill, semiclássico, tempo de Page, recuperação/Petz/5 qubits, escala $\varepsilon_{\rm HS}\sim\lvert R\rvert ^{-1/2}$ (Haar, §7.7), dependência em $\lvert E\rvert ,\lvert L\rvert $ (§7.8), Petz vs. dual (§7.9), $\delta/\varepsilon^2$ vs. $\lvert L\rvert $ (§7.10), $\varepsilon'/\varepsilon$ num passo de emissão (§7.11), norma do canal de emissão em traço nulo (§7.12), Haar vs. pior caso (§7.13), saturação de $\sqrt{\lvert R'\rvert}$ (§7.14), código explícito saturante (§7.15), cegueira em norma de traço (§7.16), conferência da cota em traço do dual (§7.17), completamento CPTP e teste de $\mathcal N(\mathbb 1)\le\tau\mathbb 1$ (§7.18), escala de $\varepsilon_1$ em Haar com $\lvert E\rvert$ crescente (§7.19), $\delta/\varepsilon^2$ com $\lvert E\rvert,\lvert L\rvert$ maiores (§7.20), norma em traço nulo para $\lvert E\rvert=7,8,9$ (§7.21), Hayden–Preskill como código, Haar contra Clifford em traço (§7.22), profundidade do circuito Clifford (§7.23), HP com estabilizadores: contagem exata, independência de $n_B$, scrambling (§7.24), decodificação explícita de Petz em HP (§7.25), HP com $k=2$: $1-F_e=1-1/\lvert S\rvert$ (§7.26), síntese da linha Hayden–Preskill (§7.27), PTM de Petz∘N = projeção no comutante (§7.28) | — | `experiments/…` | `MODEL` / numérico |

**Como verificar tudo.**

```bash
make check FILE=Horizon/Quantum/Recovery.lean   # imprime #print axioms (só os 3 padrão)
lake build                                      # biblioteca inteira
.venv/bin/python -m pytest -q                   # testes numéricos (inclui o espelho da seção 7.5)
```

## 10. Síntese: o que o projeto mostra e o que não mostra

`MODEL`. Esta seção resume, em um lugar, o alcance de tudo o que está acima. Ela **não** adiciona resultado novo; cada linha aponta para a seção onde a afirmação é justificada.

### 10.1 Três camadas, com forças diferentes

| Camada | O que é | Força | Onde |
|---|---|---|---|
| **Lean** (`THEOREM`) | Teorema 1 (recuperação exata ⇔ complemento cego); para códigos de estabilizador/HP–Clifford: $F_e(\mathcal R_{\rm Petz}\circ\mathcal N)=1/\lvert S\rvert$, ótimo entre recuperações TP, atingido por uma completação TP do Petz; vale para qualquer Clifford unitário, circuitos de $H,S,$CNOT, forma $\mathbb 1_{R_e}\otimes W$ e **toda** carta $R\otimes E$ | Verificado pelo Lean; axiomas padrão; só $\sigma\propto\mathbb 1$ | §3–§6.32 |
| **Papel** (`THEOREM` não formalizado) | Cota $\Lambda_{bb}\le F(\sigma_+,\sigma_-)$ para toda recuperação ($k=1$, estados puros, §7.30) e sua generalização $F_e\le B(V)$ para todo $k$ e estados mistos (§7.56); simetria de Pauli $F_e(\sigma)=F_e(P\sigma P^\dagger)$ (§7.55); fórmula de $F_e(\sigma)$ para $S$ abeliano e H49 **no modelo** de setores ortogonais (§7.64) | Prova revisada por mim e pelo Opus (§7.30, §7.56) ou só por mim (§7.55); **sem** revisão humana externa | §7.30, §7.55, §7.56 |
| **Numérica** (`MODEL`) | Hipóteses pré-registradas H18–H64; simulador (§7.57–§7.63) | Evidência, não prova; $n\le8$ qubits nas pré-registradas (mais uma rodada exploratória parcial com $n=10$, §7.61) | §7 |

### 10.2 O que as simulações mostram (e só isso)

1. **Clifford é um caso especial.** O resultado exato ($F_e=1/\lvert S\rvert$) não descreve o regime caótico: com scramblers caóticos (Haar, SYK$_4$ com $N=10$, circuitos locais com portas $T$) a cota $B(V)$ de §7.56 vale (nunca violada). Ela é frouxa em Haar e em SYK tardio; nos circuitos locais com $\ge4$ portas $T$ segue justa na maioria dos casos e se solta em $20$–$30\%$ deles (H53 refutada, §7.56–§7.58). SYK satura no valor de Haar em $t\sim5$–$10$ ($J=1$).
2. **Emitir um qubit por vez equivale a um só embaralhamento** quando cada etapa embaralha de verdade ($\tau=10$): diferença $\le0{,}003$ em $\bar F_e$ (§7.59). Com $\tau$ abaixo do tempo de scrambling o resultado é **trivial** (o diário ainda está no qubit emitido).
3. **A recuperação rápida (Hayden–Preskill) depende da radiação antiga.** Com $n=5$, $k=1$: com $R_e$, $\bar F_e(d=2)=0{,}95$; sem $R_e$, $0{,}27$ ($\approx1/4$, nível de “não recuperar”). Buraco jovem só recupera depois de emitir mais da metade dos qubits (§7.60).

4. **Lei de escala (SYK, $n=7,8$, $k\le2$):** $1-F_e(d)\sim c\,4^{k-d}$, inclinação $1{,}36$–$1{,}46$, independente de $n_B$ (§7.61; ajuste a 4–6 pontos; inclinação efetiva, ver as barras lá).
5. **Aproximação por produto:** $\Lambda_{bb}\approx\prod_{a:\langle a,b\rangle=1}F_a$ a $\lesssim0{,}007$ ($k\le2$, Haar e SYK), mas **não é cota** (§7.62–§7.63).

### 10.3 O que o projeto **não** mostra

* **Nada sobre buracos negros reais.** O modelo é “código quântico + scrambler” com $n\le8$ qubits (e uma rodada exploratória parcial com $n=10$, §7.61); SYK com $N=10$ Majoranas não é o limite de $N$ grande nem gravidade semiclássica.
* **Nenhuma afirmação sobre o paradoxo da informação.** A recuperação aqui é um fato da estrutura de informação do modelo, com um decodificador que **conhece** $V$ e tem acesso a $R_e$; não trata complexidade do decodificador, nem a “firewall”, nem a dinâmica semiclássica do interior (§1 do plano).
* **Subálgebras: só a ida e um exemplo (§6.33).** A volta (comutação $\Rightarrow$ reconstrução) não está formalizada.
* **Só $\sigma\propto\mathbb 1$ em Lean.** Para $\sigma$ genérico há uma simetria provada no papel (§7.55), uma fórmula fechada **só para $S$ abeliano** (verificada em 17 casos, e com H49 provada no modelo de setores ortogonais, §7.64) e **nenhuma fórmula para $S$ não abeliano**.
* **Cota justa fora de Clifford:** não existe. $B(V)$ é justa em Clifford e em casos particulares (§7.56), e frouxa em Haar; o caso intermediário (§7.57) mostra justeza **por caso**, sem regra.
* **Dopagem genuína** (um qubit de $T$ cruzando o corte $R/E$) foi pouco amostrada.

### 10.4 Problemas abertos, em ordem de custo crescente

1. Revisão humana externa dos enunciados de `StabIso` e dos teoremas finais (§6.25–6.32): reduz risco de erro sistemático compartilhado por mim e pelo Opus.
2. Lei de escala de $1-F_e(d)$ com $n$ maior e $k\ge2$, com ajuste e barras de erro (observação $\sim4^{-d}$ de §7.59 é só $k=1$, $n\le6$).
3. Cota **justa** para códigos não Clifford genéricos (H62/H63: o produto das fidelidades é uma boa **aproximação** de $\Lambda_{bb}$ para $k=1,2$, erro $\lesssim0{,}007$, mas não é exata e **não é cota**: viola em até $\sim2\times10^{-3}$); prova de H49 fora do modelo abeliano (provada **no modelo** de setores ortogonais e verificada em 17 casos, §7.64). (H51 está provada no papel, §7.56; falta Lean.)
4. Fórmula de $F_e(\sigma)$ para $S$ **não abeliano** (para $S$ abeliano há fórmula verificada, §7.64) e formalização do Petz com $\sigma$ genérico em Lean.
