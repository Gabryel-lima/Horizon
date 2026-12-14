# Checagem de novidade das equações do Horizon

> **Leia isto primeiro.** Este documento **não** afirma que algo é novo. Ele registra o que uma busca limitada encontrou e o que não encontrou. *Não encontrar* uma equação em poucas buscas **não prova** que ela seja inédita: provas de papel de resultados "pequenos" costumam estar escondidas em apêndices, teses e notas. Quem pode afirmar novidade é um especialista que leia a literatura de verdade (ver §4).

Data da busca: 2026-12-14. Autor da busca: Claude (assistente), a pedido de Gabryel.

## 1. Como a busca foi feita (e seus limites)

* **Ferramenta:** busca web geral (`WebSearch`), 12 consultas, em inglês. **Não** usei Google Scholar, Semantic Scholar, INSPIRE-HEP nem a busca interna do arXiv (não há API disponível nesta sessão).
* **Texto completo:** o domínio `arxiv.org` (e `ar5iv`) **estava bloqueado** na rede da sessão. Logo, **li apenas resumos e trechos devolvidos pelo buscador**, nunca os artigos inteiros. Toda afirmação "o artigo X diz Y" abaixo vem desses trechos; quando o trecho não bastou, eu escrevo "não verificado". Nenhuma prova de nenhum artigo foi conferida por mim.
* **Palavras-chave usadas (combinações):** *Hayden–Preskill Clifford decoder; Petz recovery entanglement fidelity stabilizer code; 1/|S|; information–disturbance tradeoff entanglement fidelity complementary channel; fidelity of environment states recovery bound; Petz twirl Pauli channel Clifford scrambler; Hayden–Preskill recovery fidelity extra qubits Clifford vs Haar; Barnum Knill near-optimal reversal Petz; Petz non-maximally mixed input stabilizer abelian sectors; Hansen–Pedersen Jensen operator convex; optimality condition Petz map; Yoshida Clifford Hayden–Preskill; Rampp Claeys Hayden–Preskill.*
* **Bases efetivamente alcançadas:** resultados do buscador que apontam para arXiv, journals (Quantum, PRL, JHEP), repositório da Kyoto University, Caltech. **Não alcançadas:** zbMATH, MathSciNet, Web of Science, teses não indexadas, notas de curso.
* **Viés:** só inglês, só o que o buscador ranqueou; resultados de 2026 aparecem nos trechos e **não verifiquei** seu conteúdo.

## 2. Resultado por equação

Legenda: **CONFIRMADO** = a equação/ideia aparece em fonte; **PARECIDO** = há precedente próximo, mas não vi a mesma afirmação; **NÃO ENCONTRADO** = nenhuma fonte, o que **não** é prova de novidade.

### (1) $F_e(\mathcal R_{\rm Petz}\circ\mathcal N)=1/\lvert S\rvert$ para HP–Clifford com entrada $\mathbb 1/l$ (§6.27–6.32, §7.50) — **PARECIDO; fórmula exata NÃO ENCONTRADA**

* **Precedente direto do caso extremo.** Yoshida, *Recovery algorithms for Clifford Hayden–Preskill problem*, [arXiv:2106.15628](https://arxiv.org/abs/2106.15628): para dinâmica Clifford, recuperação perfeita ocorre **se e somente se** $\Lambda_D$ é injetiva (equivalente a $N_{I_D}=1$, trechos do buscador). No vocabulário do Horizon isso é $\lvert S\rvert=1$, isto é, $F_e=1$. O artigo também liga o problema a códigos estabilizadores assistidos por emaranhamento (EAQECC). O caso $\lvert S\rvert>1$ **não** apareceu nos trechos; **não verifiquei** se o artigo dá $1/\lvert S\rvert$ ou uma fidelidade parcial.
* **Petz = protocolo de Yoshida–Kitaev em sistemas embaralhadores.** Nakayama–Miyata–Ugajin, [arXiv:2310.18991](https://arxiv.org/abs/2310.18991) ("Petz (lite) recovery map for scrambling channel"), segundo o trecho: o mapa simplifica para o adjunto do canal e equivale ao protocolo de Yoshida–Kitaev. Isto cobre a *identificação do decodificador*, não a fidelidade $1/\lvert S\rvert$.
* **Petz em estados estabilizadores.** Hu e Zou, [arXiv:2408.00857](https://arxiv.org/abs/2408.00857): fidelidade de Petz $=2^{-I(A:C|B)/2}$ para estados estabilizadores. **Grandeza diferente** (fidelidade de estado e informação mútua condicional, não $F_e$ de um código), mas mesma "rigidez estabilizadora". Serve como indício de que $F_e$ potência de 2 em Clifford não surpreende; não é a mesma equação.
* **Veredito honesto.** Uma fórmula do tipo "$F_e$ do Petz $=1/\lvert S\rvert$, onde $S$ é o grupo de Paulis lógicos que o ambiente mede" é tão natural que eu **esperaria** que exista, ao menos implícita, na literatura de EAQECC/Hayden–Preskill–Clifford. Não encontrei, mas a busca foi rasa. O que é provavelmente **específico do projeto** é a **verificação em Lean** (§6.25–6.32), e isso eu **não** busquei em repositórios de formalização (mathlib, Lean archive).

### (2) $F_e\le B(V)=4^{-k}\big(1+\sum_{b\ne0}\min_{a:\langle a,b\rangle=1}F_a\big)$ (§7.30, §7.56, H51) — **PARECIDO (família de resultados); forma específica NÃO ENCONTRADA**

* **Família.** Compromisso informação–perturbação: Kretschmann–Schlingemann–Werner, [quant-ph/0605009](https://arxiv.org/abs/quant-ph/0605009) (formulação em canais, via continuidade da dilatação de Stinespring); Bény–Oreshkov, [arXiv:0907.5391](https://arxiv.org/abs/0907.5391) (a fidelidade ótima de recuperação é dada por um problema dual no ambiente; e há recuperação quase ótima com erro até o dobro); [arXiv:1610.06169](https://arxiv.org/abs/1610.06169), Teorema 18 (dualidade entre erro de recuperação de um canal e o do complementar). Maccone, [quant-ph/0604038](https://arxiv.org/abs/quant-ph/0604038), versão entrópica.
* **O que isso implica.** A *ideia* "quanto o ambiente distingue $\Pi_+$ de $\Pi_-$ limita o que qualquer recuperação preserva" é do mesmo tipo desses teoremas. A prova do Horizon usa um lema de purificação ($\lvert\langle\psi|1\otimes X|\varphi\rangle\rvert\le F(\rho,\sigma)$) e monotonicidade de $F$, ferramentas padrão. Por isso, a prova ser curta **não** é sinal de novidade; é sinal de que se parece com argumentos conhecidos.
* **Não encontrado:** a expressão fechada $B(V)$ com $\min$ sobre Paulis anticomutantes e soma sobre $b\ne0$, nem a cota por Pauli $\Lambda_{bb}\le F(\sigma_+,\sigma_-)$. A dualidade de Bény–Oreshkov é **mais forte** (dá o ótimo exato por otimização), mas **não** dá uma fórmula fechada por Pauli; a utilidade de $B(V)$ é ser calculável sem otimizar. Se isso é novo, é novidade **de formulação**, e ainda **não** vi o texto completo dos artigos citados para comparar.
* **Aviso do próprio projeto (§7.56, §10):** $B$ é justa só em Clifford; em Haar a folga é ~0,23. Isso enfraquece o interesse prático.

### (3) $F_e(\sigma)=\sum_\chi\big(\operatorname{Tr}[\sigma_\chi^{-1/2}\Pi_\chi\sigma^{3/2}\Pi_\chi]\big)^2$ ($S$ abeliano) e prova de H49 no modelo de setores ortogonais (§7.64, PR #112) — **NÃO ENCONTRADO; ferramentas PARECIDAS**

* **Ferramentas conhecidas.** (a) O mapa de Petz e sua fidelidade com entrada genérica $\sigma$: Barnum–Knill, [quant-ph/0004088](https://arxiv.org/abs/quant-ph/0004088) (reversão quase ótima, erro $\le2\times$ o ótimo). (b) A desigualdade de Jensen para operadores (Hansen–Pedersen), usada na prova de H49: **conhecimento prévio meu, não confirmado nesta busca** (a busca por ela aplicada a este problema não retornou nada). (c) Condição de otimalidade do Petz para $F_e$: Li–Wang–Zheng–Wong–Jiang, *Optimality Condition for the Petz Map*, [arXiv:2410.23622](https://arxiv.org/abs/2410.23622) (PRL 134, 200602): condição necessária e suficiente, e violação detectável por um comutador em casos especiais. **Relevante** para o tema "quando $F_e(\sigma)$ do Petz é ótimo", mas **não li o teorema**.
* **Precedente parcial de forma.** Miyaji–Yano, [arXiv:2311.02881](https://arxiv.org/abs/2311.02881): para $\rho$ diagonal, a $F_e$ do Petz tem forma $c_1+(c_2/d)\sum_ap_a^2$ (trecho do buscador). A estrutura "$\sum p^2$" lembra o $F_{\rm pred}=\sum_\chi p_\chi^2$ do Horizon (o limite inferior de H49). Isto é **um indício de que a parte "diagonal/bloco-diagonal" é conhecida**, e o ganho do Horizon estaria no termo de coerências entre setores. Não verifiquei.
* **Veredito.** A fórmula com $\sigma^{3/2}$ e $\sigma_\chi^{-1/2}$ não apareceu. Mas ela vem de uma **hipótese estrutural** (setores com imagens ortogonais em $R$) que **não** foi derivada de `StabIso`. Isto é, mesmo se for nova, vale **no modelo** e em 17 casos numéricos; não é teorema geral do código (§7.64, "O que NÃO foi provado").

### (4) Lei $1-F_e\sim c\,4^{k-d}$ (numérica; PR #108, §7.59, §7.61) — **PARECIDO com cota conhecida; lei empírica NÃO ENCONTRADA**

* **Precedente.** Hayden–Preskill original, [arXiv:0708.4025](https://arxiv.org/abs/0708.4025): para $U$ Haar, a decodificação tem alta fidelidade quando o número de qubits extras recuperados supera o tamanho do diário; o erro cai exponencialmente no excesso. A busca devolveu a forma $1-F\lesssim d_A/d_D$ (trecho de uma fonte secundária; **não** conferi na fonte primária). Rampp–Claeys, [arXiv:2312.03838](https://arxiv.org/abs/2312.03838) (*Quantum* 2024): soluções **exatas** do erro de decodificação para circuitos Haar e dual-unitários, o que, em princípio, **contém** o caso Haar.
* **Cuidado com a comparação.** O Horizon mede $1-F_e$ (fidelidade de emaranhamento do Petz) para SYK$_4$; HP e Rampp–Claeys medem outro erro (distância/informação mútua) em outro modelo. A razão $4$ por qubit **não** é diretamente a mesma coisa que $d_A/d_D=2^{-d}$ sem uma conversão (fidelidade vs. distância de traço). Eu **não** fiz essa conversão; o próprio §7.61 apresenta a lei só como heurística $O(l^2/\lvert D\rvert^2)$.
* **Veredito.** O comportamento qualitativo (decaimento exponencial) é **conhecido**. A medição com SYK$_4$, $n\le8$, e a inclinação $1{,}36$–$1{,}46$ não foram encontradas; mas são **numéricas, com 3–5 pontos**, e dificilmente constituem "equação nova".

### (5) Outras equações centrais dos docs

| Resultado do Horizon | Situação | Fonte / observação |
|---|---|---|
| Teorema 1: recuperação exata $\Leftrightarrow$ complemento cego (§6) | **Conhecido** (conhecimento prévio meu, **não** conferido nesta busca) | Equivalência Knill–Laflamme / Schumacher–Westmoreland / Bény–Oreshkov ([0907.5391](https://arxiv.org/abs/0907.5391) cobre a versão aproximada). A contribuição do Horizon é a **formalização em Lean**, não o enunciado. |
| Mapa de Petz e recuperação exata (§6.8) | **Conhecido** | Petz; Barnum–Knill [quant-ph/0004088](https://arxiv.org/abs/quant-ph/0004088). |
| Estrutura de Harlow (§6.10) | **Conhecido** | O próprio doc já a cita; **não** reverifiquei. |
| $F_e=4^{-k}\sum_p\Lambda_{pp}$ com base de Pauli (§6.22) | **Conhecido na essência** (fórmula padrão de fidelidade média/emaranhamento via matriz de transferência de Pauli) | Conhecimento prévio, **não** conferido na busca. |
| Cota de otimalidade $F_e\le1/\lvert S\rvert$ para toda recuperação TP (§6.30) | **PARECIDO** com o item (1)/(2) | Segue o mesmo padrão informação–perturbação; Bény–Oreshkov dá a dualidade geral. |
| H62/H63: produto das fidelidades aproxima $\Lambda_{bb}$ | **NÃO ENCONTRADO** | Aproximação numérica sem teorema (§7.62–7.63); **não é cota**. |

## 3. Síntese (o que dá para dizer hoje)

1. **Nenhuma equação aqui pode ser declarada nova com base nesta busca.** O máximo defensável é: *"não encontrei esta forma exata em uma busca rasa; resultados vizinhos existem"*.
2. **Mais provável de ser "conhecido em essência":** $F_e=1/\lvert S\rvert$ (item 1) e a cota de §7.30/§7.56 (item 2). O primeiro por estar no coração do tema Clifford–Hayden–Preskill (Yoshida), o segundo por ser da família informação–perturbação.
3. **Candidatos mais plausíveis a conter algo específico** (sem garantia): a fórmula (3) para $F_e(\sigma)$ com $S$ abeliano e a divisão "bloco-diagonal vs. coerências" que explica por que H48 falhou. Isso pede leitura de Miyaji–Yano e de Li et al.
4. **O que é quase certamente específico do projeto**, mas de outro tipo: a **formalização em Lean 4** de H17 e do Teorema 1, e a bateria numérica pré-registrada. Isso é contribuição de verificação, não de enunciado, e eu **não** busquei se existe formalização semelhante.

## 4. O que NÃO foi verificado

* **Nenhum artigo foi lido por inteiro** (bloqueio de rede). Todos os trechos vêm de resumos devolvidos pelo buscador; pode haver erro de paráfrase do buscador.
* **Não busquei** em: Google Scholar, INSPIRE-HEP, Semantic Scholar, zbMATH; teses (só apareceu uma de Kyoto); notas de curso; literatura em outros idiomas.
* **Não busquei formalizações** (Lean/Isabelle/Coq) de recuperação quântica, Petz ou códigos estabilizadores.
* **Não conferi** Hansen–Pedersen, Schumacher–Westmoreland, Knill–Laflamme, Harlow: são **conhecimento prévio meu**, sem fonte retornada na busca.
* **Resultados de 2025–2026** apareceram nos trechos ([2610.20515](https://arxiv.org/abs/2610.20515), [2603.06520](https://arxiv.org/abs/2603.06520), [2610.03304](https://arxiv.org/abs/2610.03304)) e **não** os abri. Podem conter a mesma fórmula.
* **Reaplicar a busca** com `arxiv.org` liberado para leitura do texto completo mudaria a conclusão de forma relevante, principalmente nos itens (1) e (3).

## 5. Próximos passos sugeridos (ordem de custo)

1. Liberar `arxiv.org` na rede da sessão e ler, nesta ordem: Yoshida 2106.15628 (existe $1/\lvert S\rvert$ para $\lvert S\rvert>1$?), Li et al. 2410.23622 (condição de otimalidade e exemplos estabilizadores), Miyaji–Yano 2311.02881 (forma da $F_e$ com $\rho$ diagonal), Bény–Oreshkov 0907.5391 (comparar com $B(V)$).
2. Escrever a pergunta de novidade para um especialista (autor de Yoshida/Li ou um grupo de QEC) com os enunciados (1)–(3) em uma página.
3. Só depois decidir se algum item merece ser chamado de resultado novo em texto externo.
