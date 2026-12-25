# Horizon: Reconstrução do Interior de Buracos Negros — Plano de Pesquisa

**Versão:** 0.2 (revisão crítica da v0.1)
**Status:** plano exploratório, sujeito a revisão contínua
**Objetivo:** formalizar em Lean, com hipóteses explícitas, sob que condições operadores associados ao "interior" de um buraco negro podem ser representados em graus de liberdade externos (radiação), e medir separadamente o que modelos físicos e dados podem ou não dizer sobre essas hipóteses.

> **Nota metodológica:** este documento pode e deve ser corrigido quando surgirem erros conceituais, resultados novos ou uma formulação melhor. O que se preserva é a validade do processo, não o texto original.

---

## 0. O que mudou da v0.1 para a v0.2

| # | Problema na v0.1 | Correção na v0.2 |
|---|---|---|
| 1 | A pergunta central $\rho_R \to O_I$ mapeava um **estado** em um **operador**: erro de tipos. Um único estado não determina operador algum. | A pergunta passa a ser sobre um mapa entre álgebras de operadores, válido numa classe de estados (seção 1). |
| 2 | O modelo $B \to R\otimes I$ tratava o interior como **fator tensorial físico**. Nesse modelo, a reconstrução de qualquer operador não trivial é impossível (Lema 0, seção 6). | O interior é um **subespaço de código** $\mathcal H_L$, codificado por uma isometria $V:\mathcal H_L\to\mathcal H_R\otimes\mathcal H_E$. |
| 3 | Curva de Page descrita como "$S(R_\text{early})\uparrow$, $S(R_\text{late})\downarrow$". | O que sobe e depois desce é $S(R_{\le t})$, a entropia de **toda** a radiação emitida até $t$ (seção 8). |
| 4 | A Fase 7 (QFT em espaço curvo) deveria "validar" a reconstrução. | O cálculo semiclássico de Hawking produz estado térmico misto: ele **é** o paradoxo. A Fase 7 vira camada de MODELO, não de teorema (seção 11). |
| 5 | O mapa de Petz era o primeiro marco, e os Resultados A/B apareciam como objetivos de descoberta. | Em dimensão finita, A/B são **FACT** conhecidos. A contribuição realista é a **formalização**. O primeiro marco passa a ser o teorema de complementaridade (seção 6), que é álgebra linear pura. |
| 6 | Não havia distinção entre **existir** um decodificador e ele ser **eficiente**. | Complexidade entra como eixo explícito (Harlow–Hayden), seção 10. |
| 7 | O "erro de reconstrução" não estava definido. | Métricas fixadas na Fase 0 (seção 4). |
| 8 | Previa dados astronômicos de radiação Hawking. | Nenhum instrumento detectou radiação Hawking astrofísica, e os números mostram por quê. A seção 13 redefine a camada empírica com o que é de fato testável. |
| 9 | Unitárias de Haar como primeiro modelo formal. | A medida de Haar fica na numérica (Python). Em Lean, usar **códigos estabilizadores e tensores perfeitos**, que são finitos e exatos. |

---

## 1. Pergunta central (tipada)

**Objetos.**

- $\mathcal H_L$: espaço de código, os graus de liberdade "do interior" (lógicos), de dimensão finita.
- $V:\mathcal H_L\to\mathcal H_R\otimes\mathcal H_E$: isometria ($V^\dagger V = 1_L$) que representa a evolução/evaporação.
  - $R$: o que o observador externo tem (radiação coletada).
  - $E$: o resto (buraco negro remanescente e radiação não coletada).
- Canal acessível: $\mathcal N(\rho) = \operatorname{Tr}_E(V\rho V^\dagger)$.
- Canal complementar: $\mathcal N^c(\rho) = \operatorname{Tr}_R(V\rho V^\dagger)$.

**Pergunta exata.**

$$
\boxed{\text{Para quais } (V,\ \mathcal A_L)\ \text{existe, para todo } O_L\in\mathcal A_L,\ \text{um } O_R \text{ em } R \text{ com } O_R V = V O_L\ \text{e}\ O_R^\dagger V = V O_L^\dagger\ ?}
$$

Aqui $\mathcal A_L$ é uma álgebra de operadores lógicos: todos, ou uma subálgebra.

Consequência direta: $\langle\psi|V^\dagger O_R V|\psi\rangle = \langle\psi|O_L|\psi\rangle$ para **todo** $|\psi\rangle\in\mathcal H_L$. Isso é independência de estado *dentro* do código.

**Pergunta aproximada.** Fixada uma métrica (seção 4), qual é o menor $\epsilon$ tal que existe um canal $\mathcal R$ em $R$ com $d(\mathcal R\circ\mathcal N,\ \mathrm{id}_L)\le\epsilon$? Como $\epsilon$ depende de $\dim\mathcal H_L$, da quantidade de radiação coletada e do modelo de $V$?

**Pergunta de complexidade (separada).** Quando $\mathcal R$ existe, qual o custo de implementá-lo, por exemplo o tamanho de circuito? Existir não implica ser eficiente.

O projeto **não** busca uma "imagem" do interior.

---

## 2. Princípio metodológico: três camadas

```text
MATEMÁTICA FORMAL (Lean)   →  "a conclusão segue destas hipóteses"
        ↓
MODELO FÍSICO              →  "estas hipóteses representam um cenário plausível"
        ↓
DADOS / EXPERIMENTO        →  "o cenário bate com a natureza"
```

O que cada camada valida:

- Um teorema em Lean **não** precisa de dados para ser verdadeiro. Ele é verdadeiro relativo às hipóteses.
- Dados **nunca** validam um teorema. Eles testam se as **hipóteses** do modelo descrevem algum sistema real.
- Logo, "falta de validação fora do Lean" significa: falta testar as hipóteses (unitariedade da evaporação, embaralhamento rápido, estrutura de código). A seção 13 discute onde isso é possível hoje, que é em poucos lugares e quase nenhum astrofísico.

---

## 3. Marcação epistêmica e o que já se sabe

Toda afirmação no repositório recebe uma etiqueta:

- `FACT`: resultado estabelecido na literatura (com referência).
- `THEOREM`: demonstrado **neste repositório** em Lean, com `#print axioms` limpo.
- `CONJECTURE`: enunciado preciso ainda não demonstrado.
- `MODEL`: simplificação física assumida.
- `SPECULATION`: possibilidade exploratória, sem enunciado preciso.

**Resultados conhecidos que este projeto reformaliza (não redescobre):**

| Resultado | Etiqueta | Referência |
|---|---|---|
| Recuperação exata ⇔ complementar constante ⇔ reconstrução de operadores | FACT | Knill–Laflamme (1997); Beny–Kempf–Kribs (2007); Harlow (2017) |
| Petz: $\mathcal R\circ\mathcal N(\rho)=\rho$ ⇔ $D(\rho\|\sigma)=D(\mathcal N\rho\|\mathcal N\sigma)$ | FACT | Petz (1986, 1988) |
| Petz com $\sigma$ maximamente misto no código recupera códigos exatamente corrigíveis | FACT | Barnum–Knill (2002); Ng–Mandayam (2010) |
| Recuperação aproximada universal (Petz rotacionado), cota em fidelidade | FACT | Junge–Renner–Sutter–Wilde–Winter (2018) |
| Troca informação–perturbação: complementar ≈ constante ⇔ recuperação ≈ possível | FACT | Kretschmann–Schlingemann–Werner (2008) |
| Entropia média de subsistema de estado de Haar (curva de Page) | FACT | Page (1993); provas: Foong–Kanno, Sánchez-Ruiz, Sen |
| Hayden–Preskill: após o tempo de Page, pouco mais que $k$ qubits de radiação recuperam $k$ qubits lançados | FACT (em modelo de Haar/2-design) | Hayden–Preskill (2007) |
| Decodificar radiação de Hawking é plausivelmente exponencialmente difícil | CONJECTURE (com evidência) | Harlow–Hayden (2013); Brown et al. (*Python's lunch*, 2019) |
| Fórmula de ilhas / curva de Page em gravidade semiclássica | FACT em modelos específicos (JT, 2D) | Penington; Almheiri–Engelhardt–Marolf–Maxfield; AHMST; PSSY (2019–2020) |
| Reconstrução do interior via Petz | FACT em modelos específicos | Cotler et al. (2019); Penington (2019) |

**Contribuição original realista:** uma formalização em Lean, verificada e com hipóteses explícitas, da cadeia código → complementaridade → Petz → modelo discreto de evaporação. Conjecturas novas só depois disso, e marcadas como tal.

---

## 4. Fase 0: congelar a pergunta

Decisões fixadas (mudar exige registrar no changelog):

| Decisão | Escolha v0.2 | Justificativa |
|---|---|---|
| O que é "interior" | Subespaço lógico $\mathcal H_L$ via isometria $V$ | O modelo de fator tensorial é trivialmente impossível (Lema 0) |
| Dimensão | Finita | É o que o Lean e o Mathlib suportam hoje |
| Classe de estados | Todos os estados de $\mathcal H_L$ (pior caso). Depois: classes restritas | Independência de estado no código é a afirmação forte |
| Operadores | Primeiro $\mathcal A_L$ = todos. Depois subálgebras | A subálgebra permite reconstrução parcial |
| Graus acessíveis | Fator $R$ escolhido. Variar $\lvert R\rvert $ dá a "curva de reconstrução" | |
| Erro exato | Igualdade de operadores | |
| Erro aproximado | (i) entanglement fidelity; (ii) norma diamante $\|\mathcal R\circ\mathcal N-\mathrm{id}\|_\diamond$ | Pior caso (diamante) e caso típico são teoremas diferentes |
| Modelo de evaporação | Formal: códigos estabilizadores / tensores perfeitos. Numérico: circuitos de Haar e aleatórios | Exatidão em Lean e estatística na numérica |

---

## 5. Fase 1: infraestrutura mínima em Lean

**Auditoria feita (2026-11-30): ver [`docs/auditoria_physlib.md`](docs/auditoria_physlib.md).** O *Lean-QuantumInfo* foi incorporado ao **Physlib**, que usa as mesmas versões de Lean e Mathlib do Horizon e já tem estados, canais CPTP, traço parcial, dual, dilatação unitária, entropias, DPI e subaditividade forte. Recomendação: adotar o Physlib como dependência e construir só o que falta (Lema 0, Teorema 1, Petz).

Ordem de prioridade (sem entropia no início):

1. Isometrias, $V^\dagger V=1$.
2. Traço parcial $\operatorname{Tr}_E$, $\operatorname{Tr}_R$ e suas propriedades (linearidade, ciclicidade parcial, $\operatorname{Tr}_R(A\otimes B)=\operatorname{Tr}(A)\,B$).
3. Canais via Stinespring e via Kraus, com prova de equivalência na direção necessária.
4. Adjunto de Heisenberg $\mathcal N^\dagger$.
5. Só depois: $\log$, entropia de von Neumann, entropia relativa.

**Marco 1:** propriedades do traço parcial e da composição de canais, sem `sorry`, com `#print axioms` mostrando só `propext`, `Classical.choice` e `Quot.sound`.

---

## 6. Fase 2: o primeiro teorema (complementaridade exata)

**Lema 0 (no-go para fator tensorial).** `THEOREM-alvo`
Se $O_R\otimes 1_I = 1_R\otimes O_I$ em $\mathcal H_R\otimes\mathcal H_I$, então existe $c$ com $O_R=c\,1_R$ e $O_I=c\,1_I$.
*Ideia:* aplicar $\operatorname{Tr}_R$ e $\operatorname{Tr}_I$ aos dois lados.
*Leitura física:* não se reconstrói um fator que não se acessa. É a versão operatorial da não-clonagem.

**Teorema 1 (complementaridade).** `THEOREM-alvo`
Seja $V:\mathcal H_L\to\mathcal H_R\otimes\mathcal H_E$ uma isometria. São equivalentes:

1. **(Recuperação)** existe um canal $\mathcal R$ em $R$ com $\mathcal R\circ\mathcal N=\mathrm{id}_L$.
2. **(Complemento cego)** existe um estado $\omega_E$ com $\mathcal N^c(\rho)=\operatorname{Tr}(\rho)\,\omega_E$ para todo $\rho$.
3. **(Reconstrução de operadores)** para todo $O_L$ existe $O_R$ com $O_RV=VO_L$ **e** $O_R^\dagger V=VO_L^\dagger$. (Sem a segunda condição a equivalência é falsa: contraexemplo com $\dim\mathcal H_L=2$ e suportes ortogonais em $R$, ver comentário em `ReconstrucaoComplementoCego.lean`.)

Estratégia formal sugerida:

- (2) ⇔ condição de Knill–Laflamme para "apagar $E$": $V^\dagger(1_R\otimes Y_E)V = c(Y)\,1_L$ para todo $Y_E$, já que $\operatorname{Tr}(Y\,\mathcal N^c(\rho)) = \operatorname{Tr}(\rho\,V^\dagger(1\otimes Y)V)$.
- (2) ⇒ estrutura $V|\psi\rangle = U_R\big(|\psi\rangle_{R_1}\otimes|\chi\rangle_{R_2E}\big)$ (Harlow 2017). Daí (3) com $O_R = U_R(O_L\otimes 1)U_R^\dagger$ e (1) por construção explícita.
- (3) ⇒ (2): usando $O_RV=VO_L$ e $O_R^\dagger V = VO_L^\dagger$ (logo $V^\dagger O_R = O_LV^\dagger$) e o fato de $O_R\otimes1$ comutar com $1\otimes Y$, obtém-se $V^\dagger(1\otimes Y)V\,O_L = O_L\,V^\dagger(1\otimes Y)V$ para todo $O_L$. Um operador que comuta com toda a álgebra $B(\mathcal H_L)$ é escalar.

A direção (3) ⇒ (2) é curta e é boa para começar.

**Por que este teorema primeiro:** é exato, de dimensão finita, sem logaritmo nem entropia. E é exatamente a "reconstrução do interior" em versão de código.

---

## 7. Fase 3: o mapa de Petz

$$
\mathcal R_{\sigma,\mathcal N}(X)=\sigma^{1/2}\,\mathcal N^\dagger\!\big(\mathcal N(\sigma)^{-1/2}X\,\mathcal N(\sigma)^{-1/2}\big)\,\sigma^{1/2}
$$

com $\mathcal N(\sigma)$ inversível no suporte. **A hipótese de suporte é um campo explícito da estrutura**, não algo implícito.

Lemas, em ordem de dificuldade:

| Lema | Enunciado | Dificuldade |
|---|---|---|
| P1 | $\mathcal R_{\sigma,\mathcal N}(\mathcal N(\sigma))=\sigma$ | baixa (CFC) — ✅ `petz_fixes` |
| P2 | $\mathcal R_{\sigma,\mathcal N}$ é completamente positivo | média — ✅ forma de Kraus por construção + fórmula `petz_eq` |
| P3 | $\mathcal R_{\sigma,\mathcal N}$ preserva traço no suporte de $\mathcal N(\sigma)$ | média — ✅ `petz_tp` |
| P4 | Sob o Teorema 1(2), com $\sigma=1_L/d_L$: $\mathcal R\circ\mathcal N=\mathrm{id}_L$ | média — ✅ `petz_recovers_of_blind` (qualquer $\sigma=c^2\mathbb 1$) |
| P5 | Teorema de Petz (⇐) | **alta**: precisa do *caso de igualdade* da DPI (a DPI do Physlib não basta; ver `docs/auditoria_physlib.md` §6) — entra como hipótese explícita |
| P6 | Recuperação aproximada (JRSWW) | **muito alta** |

**Política para P5/P6:** não declará-los com `axiom`. Se forem necessários antes de estarem provados, entram como **hipóteses explícitas** dos teoremas que os usam (`(h : DPIHolds ...)`). Assim `#print axioms` continua honesto e a dependência fica visível na assinatura.

---

## 8. Fase 4: modelos discretos de evaporação e curva de Page

**Correção conceitual.** Seja $R_{\le t}$ a radiação emitida até o passo $t$ e $B_t$ o buraco negro remanescente, com o estado total puro. A curva de Page é

$$
t\ \mapsto\ S(R_{\le t}),
$$

que cresce até o **tempo de Page** (quando $\log\dim R_{\le t}\approx\log\dim B_t$) e depois decresce. Após o tempo de Page, a radiação nova é purificada pela radiação antiga. É isso que torna o interior (o parceiro do quantum de Hawking) codificado em $R_{\le t}$.

**Modelos:**

| Modelo | Onde | O que mostra |
|---|---|---|
| Circuitos de Haar / aleatórios, $n\le 30$ qubits | Python (numérico) | Curva de Page, Hayden–Preskill, erro de Petz em função de $\lvert R\rvert $ |
| Código estabilizador (ex.: código $[[5,1,3]]$) | Lean + Python | Teorema 1 numa instância concreta e decidível |
| Tensores perfeitos / rede HaPPY pequena | Lean (instâncias) + Python | Reconstrução dependente da região, complementaridade |
| Hayden–Preskill com Clifford aleatório (2-design) | Python. Lean só em instâncias | Limiar de decodificação |

**Status (Fase 4, parte 1):** modelo discreto `stepV` formalizado (`chanC_step`, `blind_step`, `recovery_persists`) e linha do tempo do $[[5,1,3]]$ (`five_qubit_timeline`: cego ⇔ $t\ge3$); ver `docs/MATEMATICA.md` §6.13. Pendente: identificar corte $t+1$ com `stepV`, cegueira aproximada (Haar).

**Auditoria da fase 2 (KL aproximado):** `docs/auditoria_mathlib_fase2.md` — o Mathlib fixado não tem norma de traço, Schatten, fidelidade nem SVD matricial; rota recomendada: Petz em HS + conversão por $\sqrt d$.

**Marco 4:** para uma instância estabilizadora explícita, provar em Lean que a região $R$ reconstrói o qubit lógico e que $R^c$ não aprende nada (Teorema 1 aplicado), e reproduzir numericamente a curva de Page do modelo de Haar com a fórmula de Page sobreposta.

---

## 9. Fase 5: reconstrução de operadores, versão aproximada e dependência de estado

1. **Exata:** $O_R = U_R(O_L\otimes 1)U_R^\dagger$ (do Teorema 1). Também $O_R=\mathcal R^\dagger(O_L)$ para $\mathcal R$ de recuperação. **Verificar** em Lean que as duas construções coincidem no código.
2. **Aproximada:** se $\|\mathcal N^c - \text{(canal constante)}\|_\diamond\le\delta$, então existe $\mathcal R$ com erro $O(\sqrt\delta)$ (KSW 2008). `FACT`; formalização é meta de longo prazo.
3. **Subálgebras:** reconstrução de $\mathcal A_L\subsetneq B(\mathcal H_L)$ (OAQEC, Beny–Kempf–Kribs). Fundamental para "parte do interior".
4. **Dependência de estado:** quando $\dim\mathcal H_L$ excede o que $R$ pode codificar, não há $O_R$ universal, mas pode haver um para cada estado. Enunciar com precisão: é o centro do debate Papadodimas–Raju vs. AMPS.

---

## 10. Fase 6: limites, contraexemplos e complexidade

Classes crescentes $\mathcal C_1\subset\mathcal C_2\subset\cdots$ (por exemplo: estabilizador → Clifford aleatório → Haar → dinâmica local hamiltoniana). Para cada uma, perguntar:

- existência de $\mathcal R$ (Teorema 1 / KSW);
- quantidade mínima de radiação necessária ($|R|$ crítico);
- tamanho máximo do código ($\dim\mathcal H_L$ vs. $|R|$);
- **complexidade** de $\mathcal R$ (profundidade de circuito no modelo numérico, cotas inferiores conhecidas);
- causalidade: o decodificador não pode usar $E$.

**Contraexemplos-alvo:**

- Lema 0 (já é um);
- código onde $R$ reconstrói uma subálgebra mas não toda $B(\mathcal H_L)$;
- modelo onde Petz falha mas outro decodificador funciona (Petz não é ótimo);
- dinâmica não embaralhadora (ex.: circuito sem emaranhamento): a curva de Page não aparece.

Um contraexemplo válido é resultado científico, não fracasso.

---

## 11. Fase 7: física semiclássica de buracos negros (camada MODELO)

**O que esta fase faz e o que não faz:**

- O cálculo de Hawking (QFT em espaço curvo, Schwarzschild) dá um estado de radiação **térmico**. `FACT`. Ele não produz a curva de Page unitária e, portanto, **não pode validar** a reconstrução das Fases 2–6.
- A ponte com as fases anteriores é a **fórmula de ilhas**:
  $$S(R)=\min\operatorname{ext}_{I}\Big[\tfrac{\mathrm{Área}(\partial I)}{4G\hbar}+S_\text{campo}(R\cup I)\Big],$$
  derivada (via *replica wormholes*) em modelos específicos, sobretudo em 2D (gravidade JT). Fora deles, é `MODEL`.
- O dicionário com o código: o interior "na ilha" ⇔ $\mathcal H_L$ reconstruível a partir de $R$ ⇔ Teorema 1 / KSW.

**Escopo em Lean:** fórmulas algébricas ($T_H$, $S_{BH}$, escalas) como definições com testes de unidades/dimensões. Avaliar o projeto *PhysLean* antes. Formalizar QFT em espaço curvo está **fora de escopo** nesta versão.

**Escopo numérico:** `experiments/semiclassical/`, com parâmetros semiclássicos de exemplares reais (seção 13.2).

Fórmulas de referência (Schwarzschild):

$$
T_H=\frac{\hbar c^3}{8\pi GMk_B},\qquad
\frac{S_{BH}}{k_B}=\frac{4\pi GM^2}{\hbar c},\qquad
t_\text{evap}\sim\frac{5120\pi G^2M^3}{\hbar c^4}\ (\text{ordem de grandeza})
$$

---

## 12. Fase 8: geometria emergente — `SPECULATION`

"Reconstruir $g_{\mu\nu}$ a partir de correladores" de um número finito de qubits **não tem hoje enunciado preciso** neste projeto. Só abrir esta fase quando houver uma conjectura formulável. Candidatas: reconstrução de distâncias a partir de informação mútua em redes de tensores, ou o dicionário de RT em redes HaPPY.

**Critério de entrada:** um enunciado escrito como `CONJECTURE`, com hipóteses e uma métrica de sucesso.

---

## 13. Camada empírica: o que existe, o que não existe, o que simular

### 13.1 Existe telescópio ou observatório que meça radiação Hawking?

**Não.** Até onde vai a literatura conhecida por este documento: **nenhuma detecção** de radiação Hawking de buraco negro astrofísico ou primordial. `FACT` (reverificar periodicamente). Os números abaixo, gerados por `experiments/semiclassical/exemplars.py`, mostram por quê:

| Objeto | $M$ [kg] | $T_H$ [K] | $T_H/T_\text{CMB}$ | $L$ [W] | $t_\text{evap}$ [anos] | $S_{BH}$ [bits] |
|---|---|---|---|---|---|---|
| Sgr A* | 8.6e36 | 1.4e-14 | 5.3e-15 | 4.9e-42 | 1.7e87 | 2.8e90 |
| M87* | 1.3e40 | 9.5e-18 | 3.5e-18 | 2.1e-48 | 5.8e96 | 6.4e96 |
| Cygnus X-1 | 4.2e31 | 2.9e-9 | 1.1e-9 | 2.0e-31 | 2.0e71 | 6.8e79 |
| Remanescente GW150914 | 1.2e32 | 1.0e-9 | 3.7e-10 | 2.3e-32 | 5.0e72 | 5.8e80 |
| 1 $M_\odot$ | 2.0e30 | 6.2e-8 | 2.3e-8 | 9.0e-29 | 2.1e67 | 1.5e77 |
| Primordial ~5e11 kg | 5.0e11 | 2.4e11 | 9.0e10 | 1.4e9 | 3.3e11* | 9.6e39 |

`MODEL`: corpo negro geométrico, um canal sem massa, sem fatores de corpo cinza.
\*Para buracos negros primordiais quentes, muitas espécies de partículas são emitidas e a vida real é bem menor (aqui ~24×: $3{,}3\times10^{11}$ anos no modelo contra $\approx1{,}4\times10^{10}$, a idade do universo). Por isso a literatura cita $M\approx5\times10^{11}$ kg como a massa que evapora **hoje**. Esse desvio mostra o limite da aproximação.

Leituras:

- Qualquer buraco negro com $M\gtrsim4.5\times10^{22}$ kg (~$10^{-8}M_\odot$) tem $T_H<T_\text{CMB}$: hoje ele **absorve** mais do que emite. Todos os buracos negros astrofísicos conhecidos estão nesse regime.
- Mesmo sem o CMB, $L\sim10^{-28}$ W para uma massa solar está muitas ordens abaixo de qualquer detector.
- Mais importante para este projeto: reconstruir o interior exige o **estado quântico conjunto** de praticamente toda a radiação (~$10^{77}$ bits para uma massa solar), não um espectro. Não existe sequer um protocolo de medição concebível para isso. O problema não é a sensibilidade do telescópio, é o tipo de dado.

### 13.2 Simular "de acordo com um exemplar"

É possível e útil, **com o escopo correto**:

- **O que a simulação com parâmetros reais fornece:** espectro, escalas de tempo, massa no tempo de Page, quais espécies são emitidas. É a camada semiclássica (MODEL) de um objeto específico.
- **O que ela não fornece:** dados sobre o interior. Para Schwarzschild, $M$ só fixa **unidades**: a curva de Page como função da fração evaporada $f=1-S_{BH}(t)/S_{BH}(0)$ é a mesma para Sgr A* e para Cygnus X-1, a menos do conteúdo de espécies.
- **A ponte honesta:** o modelo de brinquedo ($n\sim20$–$40$ qubits) é parametrizado pela fração $f$. O exemplar real fornece o mapa $f\leftrightarrow t$ (anos) e $f\leftrightarrow M(t)$. A simulação diz: "se a evaporação for unitária e embaralhadora (MODEL), o interior de Cygnus X-1 se tornaria reconstruível a partir de $R$ por volta de $t_\text{Page}\approx\ldots$ anos". É uma previsão condicional, não uma observação.
- **Escala:** $10^{77}$ bits contra ~30 qubits. Toda extrapolação do brinquedo para o objeto real é `MODEL` e precisa de argumento de escala explícito (por exemplo, invariância sob $n\to\infty$ com $f$ fixo, verificada numericamente para $n$ crescente).

Exemplares padrão: Sgr A* e M87* (massas por dinâmica estelar e imagem do EHT), Cygnus X-1 (binária de raios X), remanescente de GW150914 (ondas gravitacionais) e um primordial hipotético (único caso com $T_H > T_\text{CMB}$).

### 13.3 O que pode, sim, testar hipóteses do projeto

| Fonte | O que testa | O que **não** testa |
|---|---|---|
| **Processadores quânticos** (Hayden–Preskill e decodificação de *scrambling*, ex.: Landsman et al., *Nature* 2019, íons; experimentos de OTOC em supercondutores) | As hipóteses informacionais das Fases 2–6: decodificação, limiares, efeito de ruído | Que buracos negros reais se comportem assim |
| **Buracos negros análogos** (BEC, Steinhauer 2016/2019; óptica; fluidos) | Cinemática do efeito Hawking: espectro térmico e emaranhamento de pares | Interior, gravidade dinâmica, recuperação de informação |
| **Buscas de PBH em raios gama** (Fermi-LAT, H.E.S.S., HAWC, VERITAS) | Limites superiores na abundância de PBHs em evaporação | Nada sobre informação (só limites, nenhuma detecção) |
| **Ondas gravitacionais e EHT** | Parâmetros externos ($M$, spin); teste do teorema de área de Hawking em fusões (ex.: GW150914, Isi et al. 2021; eventos posteriores com SNR maior — **verificar**) | Radiação Hawking |

**Recomendação concreta:** o equivalente empírico deste projeto é rodar os decodificadores das Fases 4–6 em **hardware quântico real ou em simulação com modelos de ruído realistas**, e comparar o erro medido com as cotas provadas em Lean. É a única camada empírica em que hipótese, teorema e medida falam do mesmo objeto.

---

## 14. Pipeline computacional

```text
[Lean]   Definições → Teorema 1 → Petz (P1–P4) → instâncias estabilizadoras
                                  ↓ (enunciados e cotas)
[Python] Gerador de modelo (estabilizador | Clifford | Haar | ruído)
           ↓
         Isometria V / circuito de evaporação
           ↓
         Estado de R para |R| variável  →  curva de Page S(R≤t)
           ↓
         Decodificador (Petz | ótimo via SDP | circuito explícito)
           ↓
         Erro medido (fidelidade, diamante) vs. cota formal
           ↓
         [Opcional] Execução em hardware / simulador ruidoso
           ↓
[Semiclássico] Mapa f ↔ t, M(t) para exemplares reais (seção 13.2)
```

**Requisitos:**

- Modelos trocáveis por interface comum.
- Sementes fixas.
- Testes que comparam a numérica com as instâncias provadas em Lean (mesmo código estabilizador, mesmo resultado).

---

## 15. Critérios de sucesso

| Resultado | Forma | Status esperado |
|---|---|---|
| **A** reconstrução exata | Teorema 1 + P4 em Lean | Formalização de `FACT` |
| **B** reconstrução aproximada | Cota $\epsilon$ explícita em Lean (KSW ou JRSWW) | Formalização de `FACT`, longo prazo |
| **C** limite fundamental | Lema 0; cotas de $\lvert R\rvert $ mínimo; cotas de dimensão do código | Parte formalização, parte possível novidade |
| **D** contraexemplo | Modelos da seção 10 | Pedagógico ou novo |
| **E** generalização | Hipóteses mais fracas que as da literatura, verificadas formalmente | Onde pode haver contribuição nova |
| **F** complexidade | Medidas numéricas de custo de decodificação vs. $n$ | Evidência, não prova |
| **G** empírico | Erro de decodificação em hardware vs. cota formal | Teste das hipóteses informacionais |

**Declaração de honestidade:** A e B não são descobertas físicas. Só C, E e F podem conter resultados novos, e só se enunciados com precisão.

---

## 16. Regras de rigor

1. **Separar fato e hipótese** com as etiquetas da seção 3.
2. **Nenhuma hipótese escondida:** suportes, inversibilidade e dimensões são parâmetros explícitos. Nenhum `axiom` novo; teoremas difíceis ainda não provados entram como hipóteses nomeadas.
3. **Sucesso numérico não é prova.**
4. **Procurar falsificação:** contraexemplo, hipótese forte demais, erro numérico, dependência de base, artefato do modelo, efeito de tamanho finito ($n$ pequeno).
5. **Reconstrução ≠ observação.** Existir $\mathcal R$ ≠ ser implementável ≠ ser medível.
6. **Dados validam hipóteses, não teoremas** (seção 2).
7. **Escala:** toda afirmação que extrapola do brinquedo ($n\sim30$) para buracos negros reais ($10^{77}$ bits) é `MODEL` e precisa de argumento de escala.
8. **`#print axioms`** após cada `THEOREM`, com a saída registrada no próprio arquivo ou no CI.

---

## 17. Organização do repositório

```text
Horizon/
├── PLANO_DE_PESQUISA.md
├── README.md
├── lakefile.toml / lean-toolchain   (Mathlib fixado em versão)
├── Horizon/
│   ├── Quantum/
│   │   ├── Isometry.lean
│   │   ├── PartialTrace.lean
│   │   ├── Channels.lean          (Kraus, Stinespring, adjunto)
│   │   └── Entropy.lean           (fase posterior)
│   ├── Codes/
│   │   ├── KroneckerIdentidade.lean  (Lema 0)
│   │   ├── Complementarity.lean   (Teorema 1)
│   │   ├── Stabilizer.lean
│   │   └── FiveQubit.lean         (instância concreta)
│   ├── Recovery/
│   │   ├── Petz.lean              (P1–P4)
│   │   └── Approximate.lean       (P5/P6 como hipóteses nomeadas)
│   ├── Evaporation/
│   │   └── DiscreteModel.lean
│   └── Semiclassical/
│       └── Formulas.lean          (T_H, S_BH: só definições)
├── experiments/
│   ├── semiclassical/exemplars.py
│   ├── page_curve/
│   ├── hayden_preskill/
│   ├── petz_numerics/
│   └── hardware/                  (circuitos para processadores quânticos)
└── docs/
    └── references.md
```

---

## 18. Marcos executáveis, em ordem

1. **M0:** projeto Lake + Mathlib fixado ✅. Auditoria ✅ ([`docs/auditoria_physlib.md`](docs/auditoria_physlib.md)): adotar o Physlib.
2. **M1:** traço parcial e isometrias, sem `sorry` ✅ (`Horizon/Quantum/PartialTrace.lean`, `Channels.lean`).
3. **M2:** Lema 0 (no-go para fator tensorial) ✅ (`Horizon/Codes/KroneckerIdentidade.lean`, `#print axioms` limpo).
4. **M3:** Teorema 1: (3) ⇒ (2) ✅, (2) ⇔ Knill–Laflamme ✅ (`Channels.lean`), (2) ⇒ (1) ✅ e (3) ⇒ (1) ✅ (`Quantum/Recovery.lean`, construção explícita do canal de recuperação). (1) ⇒ (2) ✅ e portanto (1) ⇔ (2) ✅ (`Quantum/RecoveryConverse.lean`). (2) ⇒ (3) ✅ (`Quantum/Reconstruction.lean`): **Teorema 1 completo, (1) ⇔ (2) ⇔ (3)**, para $V^\dagger V=1$ e $L\neq\emptyset$. Guia: `docs/MATEMATICA.md`.
5. **M4:** recuperação exata no código ✅ (via construção de Kraus); Petz P1–P4 em Lean ✅ (`Recovery/Petz.lean`, `PinvSqrt.lean`); recuperação aproximada em HS pelo canal dual ✅ (`Quantum/ApproxRecovery.lean`, §6.14). Numérica: Petz exato em códigos cegos e infidelidade vs. $|R|$ (`experiments/petz_numerics/`).
6. **M5:** código de 5 qubits: verificação numérica ✅ (cego para $|E|\le2$); instância em Lean ✅ (`Codes/CincoQubits.lean`, cortes de cauda de 1–2 qubits; não cego para 3) e linha do tempo de evaporação ✅ (`Codes/EvaporacaoCincoQubits.lean`).
7. **M6 (numérico, em paralelo desde M1):** curva de Page de Haar vs. fórmula de Page ✅ (`experiments/page_curve/`); Hayden–Preskill com Haar ✅ (`experiments/hayden_preskill/`; versão Clifford ✅ com circuito H/S/CNOT aleatório, não uniforme); erro de Petz vs. $|R|$ ✅ (Figura 1), escala de $\varepsilon_{\rm HS}$ de Haar (§7.7–7.8), Petz vs. dual, $\delta/\varepsilon^2$ e passo de emissão (§7.9–7.13, Figura 7); cegueira aproximada sob 1 e 2 passos de emissão ✅ (`Quantum/ApproxEvaporation.lean`, §6.15). Linha Hayden–Preskill como código ✅ (§7.22–§7.27): Haar vs. Clifford em traço, estabilizadores no tableau $\mathbb F_2$, decodificação de Petz ($1-F_e=1-1/\lvert S\rvert$, hoje teorema em Lean, item 8b), aritmética da fidelidade em Lean (`Quantum/EntanglementFidelity.lean`, §6.19).
8a. **Fase 2 (parcial) ✅:** norma de traço por dualidade (`Quantum/TraceNorm.lean`, §6.16) e recuperação do dual em traço (`Quantum/ApproxRecoveryTrace.lean`, §6.17). **Pendente:** cota $O(\sqrt\varepsilon)$ com recuperador CPTP (Uhlmann/Petz aproximado). **Escopo encerrado (decisão do autor):** fase 2 completa (Uhlmann/Petz aproximado, polar/SVD) fica como trabalho futuro, ver [`docs/VALIDACAO.md`](docs/VALIDACAO.md) §4. **Preparado para validação com dados:** `make validate`, [`docs/VALIDACAO.md`](docs/VALIDACAO.md).
8. **M7:** mapa $f\leftrightarrow t$ para os exemplares reais (seção 13.2) ✅ (`experiments/semiclassical/page_time.py`). Resultado sob H1–H3 do script: $M_P/M_0=\sqrt{\eta/(1+\eta)}$ e $t_P/t_\text{evap}=1-(\eta/(1+\eta))^{3/2}$, **independentes de $M_0$**; com $\eta=4/3$ (corpo negro 3D), $t_P\approx0{,}57\,t_\text{evap}$. $\eta$ é parâmetro do `MODEL`, não resultado.
8b. **H17 em Lean e simulador leve ✅ (2026-12):** $F_e(\mathcal R_{\rm Petz}\circ\mathcal N)=1/\lvert S\rvert$ para códigos de estabilizador/HP–Clifford, ótimo e atingido por Petz TP, qualquer circuito $H,S,$CNOT (`Codes/Stabilizer*.lean`, `HP*.lean`; `MATEMATICA.md` §6.25–§6.32); cota $F_e\le B(V)$ para todo código (papel, §7.56); simulador em `experiments/bh_sim/` com circuito local+T, SYK, evaporação passo a passo, radiação antiga, lei de escala (§7.57–§7.63); síntese de alcance e limites em §10. **Pendente:** cota justa fora de Clifford, $F_e(\sigma)$ para $S$ não abeliano, revisão humana externa dos enunciados, escala $n>8$.
9. **M8:** decodificação em simulador ruidoso e, se houver acesso, em hardware.
10. **M9+:** aproximado (KSW), subálgebras, dependência de estado, complexidade. **A0 e A1 feitos (`Horizon/Quantum/SubalgebraReconstruction.lean`, §6.33). Roteiro detalhado, com marcos A0–A4 (subálgebras) e B0–B2 (custo do decodificador): seção 22.**

---

## 19. Riscos

| Risco | Mitigação |
|---|---|
| Infraestrutura de matrizes no Mathlib é trabalhosa (instâncias de índice, `Fintype`, produto de Kronecker) | Começar por instâncias concretas pequenas; avaliar *Lean-QuantumInfo* |
| P5/P6 (DPI, Lieb) consomem o projeto | Tratá-los como hipóteses nomeadas; não bloquear o resto |
| Confundir formalização de resultado conhecido com descoberta | Seção 3 e Declaração de honestidade (seção 15) |
| Extrapolação indevida do brinquedo para objetos reais | Regra 7 (seção 16) |
| Deriva silenciosa da pergunta | Fase 0 + changelog (seção 0) |

---

## 20. Referências principais (verificar edições e detalhes antes de citar)

- E. Knill, R. Laflamme, *Theory of quantum error-correcting codes*, PRA 55 (1997).
- C. Bény, A. Kempf, D. Kribs, *Generalization of quantum error correction via the Heisenberg picture*, PRL 98 (2007).
- D. Petz, *Sufficient subalgebras and the relative entropy of states of a von Neumann algebra*, CMP 105 (1986); *Sufficiency of channels over von Neumann algebras*, Q. J. Math. 39 (1988).
- H. Barnum, E. Knill, *Reversing quantum dynamics with near-optimal quantum and classical fidelity*, JMP 43 (2002).
- H. K. Ng, P. Mandayam, *Simple approach to approximate quantum error correction based on the transpose channel*, PRA 81 (2010).
- M. Junge, R. Renner, D. Sutter, M. Wilde, A. Winter, *Universal recovery maps and approximate sufficiency of quantum relative entropy*, AHP 19 (2018).
- D. Kretschmann, D. Schlingemann, R. Werner, *The information-disturbance tradeoff and the continuity of Stinespring's representation*, IEEE TIT 54 (2008).
- D. Page, *Average entropy of a subsystem*, PRL 71 (1993); *Information in black hole radiation*, PRL 71 (1993).
- P. Hayden, J. Preskill, *Black holes as mirrors*, JHEP 09 (2007) 120.
- D. Harlow, P. Hayden, *Quantum computation vs. firewalls*, JHEP 06 (2013) 085.
- A. Almheiri, X. Dong, D. Harlow, *Bulk locality and quantum error correction in AdS/CFT*, JHEP 04 (2015) 163.
- D. Harlow, *The Ryu–Takayanagi formula from quantum error correction*, CMP 354 (2017).
- J. Cotler et al., *Entanglement wedge reconstruction via universal recovery channels*, PRX 9 (2019).
- G. Penington, *Entanglement wedge reconstruction and the information paradox*, JHEP 09 (2020) 002.
- A. Almheiri, N. Engelhardt, D. Marolf, H. Maxfield, *The entropy of bulk quantum fields and the entanglement wedge of an evaporating black hole*, JHEP 12 (2019) 063.
- A. Almheiri, T. Hartman, J. Maldacena, E. Shaghoulian, A. Tajdini, *Replica wormholes and the entropy of Hawking radiation*, JHEP 05 (2020) 013.
- G. Penington, S. Shenker, D. Stanford, Z. Yang, *Replica wormholes and the black hole interior*, JHEP 03 (2022) 205.
- A. Brown et al., *The Python's lunch: geometric obstructions to decoding Hawking radiation*, JHEP 08 (2020) 121.
- K. Papadodimas, S. Raju, *An infalling observer in AdS/CFT*, JHEP 10 (2013) 212.
- A. Almheiri, D. Marolf, J. Polchinski, J. Sully, *Black holes: complementarity or firewalls?*, JHEP 02 (2013) 062.
- K. Landsman et al., *Verified quantum information scrambling*, Nature 567 (2019).
- J. Steinhauer, *Observation of quantum Hawking radiation and its entanglement in an analogue black hole*, Nat. Phys. 12 (2016).
- M. Isi et al., *Testing the black-hole area law with GW150914*, PRL 127 (2021).
- B. Carr et al., *Constraints on primordial black holes*, Rep. Prog. Phys. 84 (2021).

---

## 21. Estado do projeto

- **Versão:** 0.2
- **Natureza:** plano de pesquisa exploratório.
- **Status científico:** nenhuma conclusão assumida. Os resultados de reconstrução em dimensão finita citados na seção 3 são conhecidos. O projeto os reformaliza e procura limites, generalizações e testes de hipóteses.
- **Regra de evolução:** este plano pode ser revisado a qualquer momento. Toda mudança na pergunta central (seção 1) ou nas decisões da Fase 0 (seção 4) é registrada na seção 0.

---

## 22. Fio condutor e roteiro atual (2026-12)

> **Para que serve esta seção.** Evitar a deriva. Toda tarefa nova do projeto tem de responder à pergunta central abaixo; se não responde, vai para a lista "fora do fio" e não entra no roteiro.

### 22.1 A pergunta central, em uma frase

**Quais operadores do interior podem ser reconstruídos a partir de $R$, sob que condição sobre $E$, e com que custo?** (Reconstrução de **operadores**, não de estado nem de geometria.)

### 22.2 O que já está firme e o que é a próxima fronteira

| Pergunta | Estado | Onde |
|---|---|---|
| **Todos** os operadores de $L$ são reconstruíveis $\Leftrightarrow$ $E$ cego | `THEOREM` em Lean | §6, `reconstruction_iff_blind` |
| **Só alguns** operadores (uma subálgebra $\mathcal A$) são reconstruíveis $\Leftrightarrow$ ? | **em andamento (Linha A):** A0 e A1 ✅ (ida e exemplo); a volta está pendente | §22.3, `MATEMATICA.md` §6.33 |
| Reconstruir é **barato** ou **caro**? | **aberto: Linha B** | §22.4 |
| A natureza satisfaz "$E$ cego"? | fora do alcance da matemática do projeto (`MODEL`) | §1.10 de `NARRATIVA.md` |

### 22.3 Linha A: reconstrução de subálgebras (Lean, prioridade 1)

**Enunciado-alvo (a validar pelo Opus antes de formalizar).** Seja $V:\mathbb C^l\to\mathbb C^r\otimes\mathbb C^e$ isometria e $\mathcal A\subseteq M_l(\mathbb C)$ uma $*$-subálgebra. Candidata:

$$
\begin{aligned}
&\forall a\in\mathcal A\ \exists\,\tilde a:\\
&\quad(\tilde a\otimes\mathbb 1)V=Va,\ \ (\tilde a^\dagger\otimes\mathbb 1)V=Va^\dagger\\
&\Longleftrightarrow\ \forall a\in\mathcal A,\ \forall y:\ [\,a,\,V^\dagger(\mathbb 1\otimes y)V\,]=0.
\end{aligned}
$$

Leitura: $R$ reconstrói $\mathcal A$ exatamente quando **tudo o que $E$ enxerga** (os operadores $V^\dagger(\mathbb 1\otimes y)V$) **comuta com $\mathcal A$**. Se $\mathcal A=M_l$, o lado direito diz que $V^\dagger(\mathbb 1\otimes y)V$ está no centro, isto é, é múltiplo de $\mathbb 1$: é o complemento cego do Teorema 1. **Fonte verificada (2026-12-15, texto lido em arXiv).** Harlow, *The Ryu–Takayanagi Formula from Quantum Error Correction* (arXiv:1607.03901), **Teorema 5.1**: para uma álgebra de von Neumann $M$ (em dimensão finita: $*$-fechada e unital) sobre o subespaço de código, são equivalentes (2) "para todo $\tilde O\in M$ existe $O_A$ com $O_A\lvert\tilde\psi\rangle=\tilde O\lvert\tilde\psi\rangle$ **e** $O_A^\dagger\lvert\tilde\psi\rangle=\tilde O^\dagger\lvert\tilde\psi\rangle$" e (3) "$P_{\mathrm{code}}X_AP_{\mathrm{code}}=X'P_{\mathrm{code}}$ com $X'\in M'$" (eqs. 5.11–5.12). Com $P_{\mathrm{code}}=VV^\dagger$, (3) diz que $V^\dagger(\mathbb 1\otimes y)V\in\mathcal A'$, que é a minha condição de comutação. O caso de **subsistema** é o Teorema 4.1 (eq. 4.3: $P X_A P=(\mathbb 1_a\otimes X_{\bar a})P$), que corresponde ao marco A2. Versão em imagem de Heisenberg: Bény–Kempf–Kribs (arXiv:quant-ph/0608071), **Teorema 2**: $\mathcal A$ é corrigível $\Leftrightarrow$ $[P E_c^\dagger E_b P,X]=0$ para todo $X\in\mathcal A$, onde $E_c^\dagger E_b$ são os produtos de Kraus do canal visto por $R$ (no nosso caso, $V^\dagger(\mathbb 1\otimes\lvert c\rangle\langle b\rvert)V$). **Não verificado:** a prova de Harlow do caso geral usa o teorema de estrutura de álgebras de von Neumann de dimensão finita (apêndice A, Teoremas A.4–A.6); não conferi se o Mathlib o tem (marco A3).

**Riscos já identificados (o que o Opus deve atacar).**

1. A direção $\Leftarrow$ exige $\mathcal A$ **$*$-fechada e unital** (confirmado: Harlow trabalha com álgebra de von Neumann). As hipóteses têm de aparecer no Lean.
2. A reconstrução de Harlow é a **forte, com o mesmo $\tilde a$ para $a$ e $a^\dagger$**: $(\tilde a\otimes\mathbb 1)V=Va$ e $(\tilde a^\dagger\otimes\mathbb 1)V=Va^\dagger$. É a mesma forma que `reconstruction_iff_blind` já usa (confirmado no Lean). A forma **fraca** $V^\dagger(\tilde a\otimes\mathbb 1)V=a$ é outra coisa e fica fora.
3. Caso de borda: $\mathcal A=\mathbb C\mathbb 1$ (trivial) e $\mathcal A$ comutativa (bit clássico).

**Marcos (cada um compila e fecha antes do seguinte).**

| Marco | Conteúdo | Dificuldade |
|---|---|---|
| A0 ✅ | Ida ($\Rightarrow$): reconstruível implica comuta. Usa o adjunto embutido na forma forte (mesmo $\tilde a$ para $a$ e $a^\dagger$); **não** usa isometria nem $*$-fechamento da álgebra. `commute_seenByE_of_reconstructible`. | baixa |
| A1 ✅ | Exemplo que separa os casos: **código de cópia clássica** $V\lvert i\rangle=\lvert i\rangle_R\lvert i\rangle_E$. A subálgebra das diagonais é reconstruível; $M_l$ não é. Prova que o novo teorema não é o antigo. `copyCode_separates` (para $\lvert L\rvert\ge2$). Revisado pelo Opus (2026-12-15). | baixa |
| A2 | Caso **fator**: $\mathbb C^l=L_A\otimes L_B$, $\mathcal A=M_{L_A}\otimes\mathbb 1$. Ideia a verificar: aplicar o Teorema 1 a $W=(V\otimes\mathbb 1_{B'})(\mathbb 1_A\otimes\lvert\Phi\rangle_{BB'})$, com ambiente $E\otimes B'$. Se a comutação vale, $E\otimes B'$ é cego a $L_A$. | média |
| A3 | Caso geral (somas diretas de fatores, superseleção). Depende de uma estrutura de $*$-álgebras de dimensão finita que **não sei se o Mathlib já tem**. | alta; opcional |
| A4 | Espelho em Python (`experiments/petz_numerics/`): checar numericamente A0–A2 e o caso aproximado (defeito de comutação $\varepsilon_{\mathcal A}$ $\to$ erro de reconstrução), com figura `save_fig`. | média |

**Hipótese (esboço; o protocolo completo é fixado antes de rodar A4).** *H65:* numa família contínua de códigos que parte da cópia clássica $V\lvert i\rangle=\lvert i\rangle_R\lvert i\rangle_E$ e a deforma por um parâmetro $\theta$, o resíduo de reconstrução da álgebra das diagonais é contínuo em $\varepsilon_{\mathcal A}$ (defeito de comutação) e se anula em $\theta=0$. *Refutação:* resíduo $\ge10^{-8}$ com $\varepsilon_{\mathcal A}\le10^{-12}$, ou descontinuidade.

### 22.4 Linha B: custo do decodificador (Python, prioridade 2)

**Aviso metodológico.** "Complexidade" **não** pode ser medida por "o otimizador não achou o decodificador": isso mede o otimizador. Antes de qualquer experimento, fixar uma medida **bem definida** e declarar o que ela não mede.

| Marco | Conteúdo |
|---|---|
| B0 | Definir a medida. Candidata: número mínimo de portas de 2 qubits de um decodificador exato **construído** (não buscado). Clifford: contagem exata pela redução do tableau (polinomial em $n$). |
| B1 | Para scramblers não Clifford (SYK, circuito local com portas $T$): decodificador de Yoshida–Kitaev (desfaz o circuito conhecido) $\Rightarrow$ custo = tamanho do circuito. Compara com B0. |
| B2 | Só depois: busca variacional como **cota superior** do custo, com controle (o mesmo otimizador num caso Clifford, onde o ótimo é conhecido). |

**Hipótese pré-registrada (rodar depois de B0).** *H66:* no modelo Clifford o custo do decodificador cresce polinomialmente com $n$; no não Clifford (SYK) o decodificador de B1 cresce mais rápido que o de Clifford. *Refutação:* curvas indistinguíveis (ajuste log–log com barra de erro na inclinação) em $n=5$–$9$. Limite: $n\le9$ **não distingue polinomial de exponencial**; dizer isso na conclusão.

*Leitura relacionada (não é marco):* a conjectura "complexidade = volume" (Stanford–Susskind, 2014) liga custo de decodificação ao volume interno do buraco negro; `CONJECTURE`, ver [`docs/anexo_geometria_interior.md`](docs/anexo_geometria_interior.md) §3.3.

### 22.5 Fora do fio (anotado, não agora)

Ilhas e *replica wormholes* (fica como **dicionário** interpretativo "cego $\leftrightarrow$ dentro da cunha de $R$" só depois de A2), firewalls (AMPS), geometria emergente (`SPECULATION`), hardware (M8).

Geometria do interior (núcleo regular tipo de Sitter, expansão interna, "reciclagem" da informação): proposta registrada em [`docs/anexo_geometria_interior.md`](docs/anexo_geometria_interior.md), com mapa de compatibilidade e critério de entrada (um $V$ obtido da geometria). Fora do fio enquanto não houver esse enunciado. O anexo traz também um roteiro de estudo clássico à parte (§5), opcional e sem relação com os marcos A/B.

### 22.6 Regra anti-deriva

Cada marco acima termina com: (i) Lean compilando ou teste `pytest` passando; (ii) hipótese com critério de **refutação** escrito **antes** de rodar; (iii) documentos sincronizados (regra do `CLAUDE.md`); (iv) uma linha em "O que NÃO foi provado". Marco sem as quatro coisas não conta como concluído.
