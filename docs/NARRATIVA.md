# Horizon para quem não é físico

**Rascunho v0.1.** Este texto explica, sem fórmulas, o que o projeto Horizon fez, o que ele **não** fez e o que ainda falta. A fonte de verdade técnica continua sendo [`MATEMATICA.md`](MATEMATICA.md); este documento é a porta de entrada. Se os dois discordarem, o técnico vale.

**Como está organizado.**

| Parte | Conteúdo |
|---|---|
| 1 | A história completa em linguagem comum |
| 2 | Duas figuras que resumem a ideia |
| 3 | Glossário em analogias |
| 4 | O que podemos dizer e o que não podemos |
| 5 | Resumo de uma frase para cada seção do `MATEMATICA.md` (para estudar) |
| 6 | O que falta, em matemática, física e na ponte entre as duas |

---

## 1. A história em dez passos

### 1.1 O problema

Um buraco negro "evapora" lentamente, emitindo uma radiação (a radiação de Hawking). O cálculo original de Hawking diz que essa radiação é **térmica**: algo como o brilho de um forno, sem nenhum detalhe sobre o que caiu lá dentro. Se isso fosse tudo, a informação sobre o que entrou no buraco negro sumiria para sempre quando ele evaporasse. A mecânica quântica proíbe que a informação suma. Esse choque é o **paradoxo da informação**.

### 1.2 A saída que a física aceita hoje

A maioria dos físicos acredita que a informação **não some**: ela sai, de forma muito embaralhada, dentro da própria radiação. Uma evidência teórica é a **curva de Page**. A "desordem" da radiação coletada sobe no começo, como Hawking previu, mas depois de mais ou menos metade da vida do buraco negro ela começa a **descer**, porque a radiação passa a carregar a informação de volta. O projeto reproduz essa curva numericamente.

### 1.3 A pergunta do projeto

Admitindo que a informação sai, surge uma pergunta mais fina:

> Quem está **fora** pode, em princípio, **reconstruir** o que havia **dentro**, usando só a radiação que coletou?

Essa pergunta é matemática, e é isso que o Horizon tenta responder com rigor.

### 1.4 Uma decisão de modelagem importante

Dá para imaginar o interior como "mais uma peça" ao lado da radiação. Mas isso **não funciona**. O projeto provou (Lema 0) que, se o interior fosse uma peça separada, nenhuma operação sobre a radiação poderia mexer nele. Então o interior não pode ser uma peça separada.

A alternativa, que vem de uma ideia da computação quântica, é tratar o interior como **informação guardada em código**: espalhada por muitas peças, do mesmo modo como um código corretor de erros espalha um bit por vários. Essa é uma **escolha do modelo**, e não um fato sobre a natureza.

### 1.5 Os três personagens

- **L** (lógico): a informação do interior, o "segredo".
- **R** (radiação): a parte que **nós** temos nas mãos.
- **E** (ambiente): "todo o resto", a parte que **não** temos.

A evaporação é a operação que pega L e o espalha entre R e E.

### 1.6 O que significa "cego"

Dizemos que E é **cego** quando o que ele tem em mãos é **exatamente o mesmo**, qualquer que seja o segredo. Imagine um segredo dividido entre três pessoas, de modo que quaisquer duas o reconstroem e a terceira, sozinha, só vê ruído. Para a terceira, "sim" e "não" parecem idênticos. Ela é cega ao segredo.

### 1.7 O resultado central

O projeto provou, de forma verificada por computador, o seguinte:

> **Dá para reconstruir o interior a partir de R se, e somente se, E é cego ao interior.**

A razão é que a informação quântica **não pode ser copiada**. Se ela está espalhada entre R e E, então ou E vê um pouco dela, ou R vê tudo. Se E não vê nada, R tem de ver tudo.

Além do "existe", o projeto **constrói** o procedimento de recuperação (o mapa de Petz) e prova que ele funciona.

### 1.8 Um exemplo pequeno e concreto

No código de 5 qubits, um qubit de informação é espalhado em 5. Se o ambiente fica com **1 ou 2** qubits, ele é cego, e os outros 4 ou 3 recuperam a informação inteira. Se o ambiente fica com **3**, ele já enxerga algo e a recuperação falha. A fronteira é nítida. (Veja a Figura 2 abaixo.)

### 1.9 Quando E é "quase" cego

No mundo real nada é perfeito. O projeto também prova que, se E é **quase** cego, a recuperação é **quase** perfeita, com cotas de erro escritas explicitamente. Simulações com códigos aleatórios mostram o erro caindo à medida que a radiação coletada cresce em relação ao ambiente. A prova do caso "quase" ainda tem lacunas técnicas (Parte 6).

### 1.10 O que isso **não** diz

> **Não mostramos que o interior de um buraco negro real é reconstruível.**

Mostramos **qual condição** teria de valer. Que a natureza a satisfaça depende de três suposições que nós adotamos e não demonstramos:

1. a evaporação age como o "espalhamento em código" que modelamos;
2. o ambiente E de fato fica cego ao interior;
3. o interior pode ser descrito como informação em código.

Também não mostramos que o procedimento de recuperação seja **fácil** de executar. Na literatura há argumentos de que, para um buraco negro real, ele poderia ser absurdamente difícil.

Nenhum resultado aqui é novo para a física. Tudo já estava na literatura. A contribuição do projeto é a **formalização verificada**, com as hipóteses explícitas.

---

## 2. Figuras

![A ideia do código](figuras/fig9_ideia_codigo.png)

**Figura 1.** O interior $L$ é espalhado entre a radiação $R$ (que temos) e o resto $E$ (que não temos). (a) Se $E$ é cego, $R$ recupera o interior. (b) Se $E$ enxerga algo, não. Desenho conceitual, sem dados.

![O código de 5 qubits](figuras/fig10_cinco_qubits_leigos.png)

**Figura 2.** Código de 5 qubits. Em rosa, os qubits que temos ($R$); em verde, o ambiente cego; em laranja, o ambiente que já enxerga. Com 1 ou 2 qubits fora do nosso alcance tudo se recupera; com 3, não. Desenho conceitual. Em Lean, estão provados o corte de 1, de 2 e de 3 qubits finais; os demais subconjuntos valem por simetria e foram conferidos numericamente (ver `MATEMATICA.md` §6.11).

![O teorema cego em dados](figuras/fig11_teorema_cego.png)

**Figura 3 (com dados).** Cada ponto é um código. Eixo horizontal: quanto $E$ enxerga ($\varepsilon$, zero = cego). Eixo vertical: quanto erra a recuperação (a) e a reconstrução de operadores (b). Verde = código de 5 qubits com $E$ de 1 ou 2 qubits: cego, erro nulo. Laranja e azul = $E$ enxerga muito: erro de ordem 1. Rosa = código de 5 qubits "estragado" aos poucos: quanto menos cego, mais erra, de forma suave. O teorema só garante a ponta exata ($\varepsilon=0$); a parte suave é observação numérica (`MODEL`), detalhada em `MATEMATICA.md` §7.65.

Outras figuras com dados (curva de Page, escalas de erro, Hayden–Preskill) estão em `MATEMATICA.md` §7. Gere todas com `make figures`.

---

## 3. Glossário em analogias

Cada entrada traz o termo técnico, a analogia e a ressalva de onde a analogia falha.

| Termo | Em palavras comuns | Onde a analogia falha |
|---|---|---|
| **Qubit** | A unidade de informação quântica: um "bit" que pode estar em combinações de 0 e 1. | Ler um qubit destrói a combinação; não dá para copiá-lo. |
| **Estado** | A descrição completa do que se sabe de um sistema. | Em quântica, o estado não é só "ignorância": existem correlações sem análogo clássico. |
| **Espaço de Hilbert** | O "conjunto de todas as possibilidades" de um sistema, com uma noção de ângulo entre elas. | É um espaço de dimensão enorme, não um espaço físico. |
| **Dimensão finita** | O sistema tem um número finito de possibilidades independentes. | O buraco negro real pode não ser assim; é uma simplificação do modelo. |
| **Interior ($L$, lógico)** | A informação que queremos recuperar. | "Lógico" não é um lugar: é informação codificada. |
| **Radiação ($R$)** | A parte que coletamos. | No modelo é um bloco único; na realidade é emitida ao longo do tempo. |
| **Ambiente ($E$)** | Todo o resto, que não alcançamos. | Não é "o ambiente" do dia a dia: é só o que ficou de fora de $R$. |
| **Código (quântico)** | Maneira de espalhar informação em várias peças para proteger. | Aqui o "protegido" é o interior; o "erro" é perder o acesso a $E$. |
| **Isometria ($V$)** | A operação que espalha $L$ em $R$ e $E$ **sem perder nada**. | Preserva a informação, mas não diz como a natureza faria isso. |
| **Traço parcial** | "Olhar só uma das partes e ignorar a outra". | Ignorar não é apagar: a parte ignorada continua influenciando o que se vê. |
| **Canal** | Qualquer processo que transforma um estado em outro (inclusive com perdas). | Não é um "cano" físico. |
| **Canal complementar** | O que $E$ vê, enquanto $R$ vê o canal comum. | Os dois são "irmãos": o que um ganha, o outro perde. |
| **Complemento cego** | $E$ sempre vê a mesma coisa, qualquer que seja o interior. | Não quer dizer que $E$ não tem nada: tem, mas não depende do segredo. |
| **Knill–Laflamme** | A condição técnica que diz se um código protege contra perder certas peças. | É o critério que equivale a "complemento cego" (provado no projeto). |
| **Operadores de Kraus** | Uma lista de "ingredientes" que descreve um canal. | Ferramenta de cálculo; não são objetos físicos separados. |
| **Mapa de Petz** | Receita explícita de recuperação. | Funciona exatamente só quando $E$ é cego; no caso aproximado, só em parte. |
| **Fidelidade** | Nota de 0 a 1 que diz o quanto o estado recuperado se parece com o original. | 1 é perfeito; é uma medida, não uma probabilidade de sucesso. |
| **Norma (HS, de traço)** | Régua para medir a "distância" entre dois estados ou operações. | Réguas diferentes dão números diferentes; o projeto usa as duas e converte entre elas. |
| **Haar (aleatório)** | "Embaralhar ao máximo, sem preferência". | É um modelo de caos máximo; a natureza pode não ser tão aleatória. |
| **Clifford / estabilizadores** | Uma classe de embaralhamentos mais organizada, fácil de simular. | Mais simples que Haar, e nem sempre se comporta igual. |
| **Curva de Page** | Gráfico da "desordem" da radiação: sobe, depois desce. | É uma previsão para modelos aleatórios, não uma medição. |
| **Hayden–Preskill** | Experimento mental: jogar um diário no buraco negro e ver quanta radiação basta para lê-lo. | Pressupõe que o buraco negro já embaralha tudo ao máximo. |
| **Paradoxo da informação** | Conflito entre "a radiação é térmica" e "a informação não pode sumir". | Hoje a maioria acredita que a informação sai; como, em detalhe, é debatido. |
| **`THEOREM`** | Provado em Lean pelo computador, com as hipóteses declaradas. | Vale **só** para o enunciado formalizado; mudando uma hipótese, muda o resultado. |
| **`MODEL`** | Simplificação assumida ou cálculo numérico. | Sucesso numérico **não é prova**. |
| **`SPECULATION`** | Ideia sem enunciado preciso. | Pode ser interessante, mas não é resultado. |

---

## 4. O que podemos dizer e o que não podemos

### 4.1 Podemos dizer (provado em Lean, sob as hipóteses do modelo)

| Afirmação | Etiqueta |
|---|---|
| Se o interior fosse uma peça separada, não seria alcançável pela radiação (Lema 0). | `THEOREM` |
| Num modelo de código, reconstruir o interior a partir de $R$ **equivale** a $E$ ser cego (Teorema 1). | `THEOREM` |
| Quando vale, existe uma receita explícita de recuperação (Kraus e Petz). | `THEOREM` |
| No código de 5 qubits, o ambiente é cego com 1 ou 2 qubits finais e não é com 3. | `THEOREM` |
| Se $R$ reconstrói um operador, ele comuta com tudo o que $E$ enxerga (a ida do teorema de subálgebras); e há um código onde $R$ reconstrói parte do interior mas não tudo, embora $E$ enxergue algo. A **volta** ainda não está provada. | `THEOREM` (só a ida e um exemplo) |
| A cegueira e a recuperabilidade persistem por emissões sucessivas, no modelo discreto. | `THEOREM` |
| Se $E$ é quase cego, a recuperação é quase perfeita, com cota explícita (nas normas HS e de traço, pelo mapa dual). | `THEOREM` |
| **Códigos de estabilizador (modelo Clifford de Hayden–Preskill):** com diário de estado inicial "neutro" (maximamente misturado), a fidelidade com que o mapa de Petz recupera o diário é exatamente $1/\lvert S\rvert $, onde $S$ é o grupo de operações do diário que "vazam" para o ambiente; nenhuma recuperação física faz melhor; vale para qualquer circuito de portas $H$, $S$ e CNOT. | `THEOREM` (Lean, §6.25–6.32) |

### 4.2 Podemos dizer com cautela (evidência numérica, não prova)

| Afirmação | Etiqueta |
|---|---|
| Em embaralhamentos aleatórios, o que o ambiente enxerga do interior (o defeito de cegueira) cai com o tamanho da radiação, como $\lvert R\rvert ^{-1/2}$. Isso **não** é o erro de recuperação, que em Hayden–Preskill depende de quantos qubits foram emitidos (§7.25). | `MODEL` |
| A curva de Page aparece nos modelos aleatórios. | `MODEL` |
| Em Hayden–Preskill, "pouco mais de $k$ qubits" de radiação bastam para ler $k$ qubits do diário. | `MODEL` |
| Sob suposições do modelo, o tempo de Page é cerca de 57% da vida do buraco negro. | `MODEL` |
| Num modelo pequeno (até 8 qubits) com embaralhamento caótico (SYK), a fidelidade de recuperação do diário satura no valor de um embaralhamento aleatório completo; o erro cai ~4× a cada qubit emitido, **desde que o decodificador tenha acesso à radiação antiga**: sem ela, a recuperação fica no nível de "chute" até emitir quase tudo. | `MODEL` (§7.57–7.61) |
| A fidelidade de recuperação com um estado de entrada não uniforme é **maior** que o previsto pelo caso uniforme; para códigos de estabilizador abelianos há fórmula exata (verificada em 17 casos) e prova no papel da desigualdade. | `MODEL` + prova no papel (§7.54, §7.64) |

### 4.3 **Não** podemos dizer

| Afirmação | Por quê |
|---|---|
| "O interior de um buraco negro real é reconstruível." | A ponte com a natureza é `MODEL`: depende de três suposições não demonstradas (1.10). |
| "O ambiente de um buraco negro real é cego." | É a **premissa** do teorema, não uma conclusão. |
| "Recuperar é fácil." | O projeto não trata da dificuldade do decodificador. |
| "Descobrimos algo novo na física." | Os resultados já estavam na literatura; a contribuição é a verificação formal. |
| "A geometria do espaço-tempo emerge disso." | Sem enunciado preciso (`SPECULATION`). |
| "Um núcleo regular (tipo de Sitter) dentro do buraco negro preserva a informação." | O teorema só enxerga o código $V$, não a geometria; falta um modelo que leve uma à outra ([`anexo_geometria_interior.md`](anexo_geometria_interior.md)). |
| "A recuperação aproximada tem a melhor taxa de erro possível." | Cotas melhores (erro $\sim\sqrt\varepsilon$ por canal físico) estão **pendentes**. |
| "O resultado exato dos códigos de estabilizador vale para buracos negros caóticos." | Não: ele é um caso especial; no regime caótico (Haar, SYK) a cota usada fica frouxa e só há evidência numérica (§7.58, §7.60). |
| "O modelo mostra como resolver o paradoxo da informação." | Não: o decodificador do modelo conhece o código e usa a radiação antiga; nada se diz sobre a dificuldade de decodificar nem sobre firewalls (§10 de `MATEMATICA.md`). |

---

## 5. Resumo de uma frase para cada seção do `MATEMATICA.md`

Para estudar o documento técnico, leia primeiro esta coluna e depois entre na seção.

| Seção | Tema | Em uma frase |
|---|---|---|
| §0 | Como ler | Etiquetas, legenda dos símbolos e modelo de cada resultado. |
| §1 | Por que um código | O interior vira informação codificada, porque como peça separada seria inalcançável. |
| §2 | Álgebra linear | As ferramentas de matrizes que o resto usa. |
| §3 | Traço parcial | A operação matemática de "olhar só uma parte e ignorar o resto". |
| §4 | Canais e complemento cego | Define o que $R$ vê, o que $E$ vê, e o que é $E$ ser cego. |
| §5 | Lema 0 | Se o interior fosse uma peça separada, não haveria como alcançá-lo. |
| §6.1–6.4 | Construção da recuperação | Se $E$ é cego, constrói-se explicitamente o procedimento de recuperação. |
| §6.5 | (1)⇒(2) | Se dá para recuperar, então $E$ é cego (a volta do teorema). |
| §6.6 | (2)⇒(3) | Se $E$ é cego, todo operador do interior tem um equivalente em $R$. |
| §6.7 | O que falta | Lista de pendências do Teorema 1. |
| §6.8 | Mapa de Petz | A receita de recuperação como um processo físico válido, exato em códigos cegos. |
| §6.9 | Unicidade e Harlow | A reconstrução é única sobre o que importa; compara-se com a forma de Harlow. |
| §6.10 | Teorema de estrutura | A forma geral de um código cego (uma isometria parcial). |
| §6.11 | Código de 5 qubits | O exemplo concreto: cego com 1–2 qubits, não com 3. |
| §6.12 | KL aproximado | "Quase cego" e "quase protegido" são a mesma coisa, com o mesmo erro. |
| §6.13 | Evaporação discreta | A cegueira persiste a cada emissão no modelo passo a passo. |
| §6.14 | Recuperação aproximada (HS) | Se $E$ é quase cego, o "dual" quase recupera (mas não é um processo físico válido). |
| §6.15 | Cegueira aproximada sob emissão | O erro de cegueira cresce, de forma controlada, a cada emissão. |
| §6.16 | Norma de traço | Uma régua melhor para medir distinguibilidade, construída por dualidade. |
| §6.17 | Recuperação em traço | A recuperação aproximada medida com essa régua melhor. |
| §6.18 | Recuperação por canal físico | Versão condicional: um processo físico válido, mas só sob uma hipótese extra e com taxa lenta. |
| §7.1 | Curva de Page | Reproduz a subida e descida da desordem da radiação. |
| §7.2 | Hayden–Preskill | Pouca radiação além do mínimo já permite ler o diário. |
| §7.3–7.4 | Escalas de Hawking | Ordens de grandeza para buracos negros reais e o tempo de Page. |
| §7.5–7.6 | Petz e 5 qubits (numérico) | Conferência numérica do que foi provado. |
| §7.7–7.8 | Escala da cegueira (Haar) | O defeito de cegueira (não o erro de recuperação) cai como $\lvert R\rvert ^{-1/2}$ em embaralhamentos aleatórios. |
| §7.9 | Petz vs. dual | Petz é bem mais preciso e é um processo físico válido. |
| §7.10 | $\delta/\varepsilon^2$ | Observação numérica sobre um termo das cotas. |
| §7.11–7.15 | Passo de emissão | Quão frouxa é a cota de crescimento do erro; um código que a satura. |
| §7.16–7.18 | Conferências em traço | Confere numericamente as cotas em norma de traço e a hipótese do §6.18. |
| §7.19–7.21 | Escalas com $\lvert E\rvert $ maior | Estende os testes a ambientes maiores. |
| §7.22–7.24 | Hayden–Preskill com Clifford | Compara embaralhamentos aleatórios com os organizados, e a profundidade necessária. |
| §6.25–6.32 | Códigos de estabilizador em Lean | A recuperação de Petz recupera exatamente $1/\lvert S\rvert $ do diário; é ótima; vale para qualquer circuito $H$, $S$, CNOT. |
| §6.33 | Subálgebras (A0, A1) | Se $R$ reconstrói um operador, ele comuta com o que $E$ vê; no código de cópia, $R$ reconstrói só a parte "clássica". |
| §7.53–7.56 | Entrada não uniforme, simetria e cota | Como a fidelidade muda com o estado de entrada; uma cota que vale para qualquer código e qualquer recuperação (prova no papel). |
| §7.57–7.63 | Simulador leve (circuito local, SYK, evaporação passo a passo, radiação antiga, escala) | Evidência numérica de que Clifford é um caso especial e de que a recuperação rápida depende da radiação antiga. |
| §7.64 | Fórmula para entrada não uniforme | Fórmula exata (códigos abelianos) e explicação da refutação anterior. |
| §7.65 | O teorema cego em dados | Gráfico de quão cego é $E$ contra quão bem $R$ recupera e reconstrói (Figura 3 acima). |
| §10 | Síntese | O que o projeto mostra e o que não mostra, e problemas abertos. |
| §8 | Ligação entre camadas | Mapa de quem em Python espelha quem em Lean. |
| §9 | Índice | Tabela de todos os resultados, com nome Lean e arquivo. |

---

## 6. O que falta

### 6.1 Matemática (Lean)

1. Recuperação aproximada com **boa taxa** (erro $\sim\sqrt\varepsilon$) por processo físico válido; depende de ferramentas que o Mathlib ainda não tem.
2. Mais ferramentas de norma de traço (decomposição polar, desigualdade de Hölder, caso retangular).
3. Evaporação em **muitos** passos sem o erro crescer geometricamente.
4. Forma de Harlow com $U$ unitária: é falsa em geral (exige que a dimensão do interior divida a da radiação); falta provar o caso em que divide.
5. **Subálgebras**: reconstruir só parte do interior. **Em andamento: A0 e A1 feitos (a ida do teorema e um exemplo em que $R$ reconstrói só parte do interior, `MATEMATICA.md` §6.33); falta a volta. Roteiro em `PLANO_DE_PESQUISA.md` §22.3.**
6. **Dependência de estado**: o interior maior do que $R$ consegue codificar. É o centro do debate entre Papadodimas–Raju e AMPS.
7. Código de 5 qubits completo: demais subconjuntos $E$ por simetria e descrição por estabilizadores.

### 6.2 Limites e contraexemplos

8. Quanta radiação é o mínimo necessário e quão grande pode ser o código.
9. **Complexidade** do decodificador (Harlow–Hayden): o quão difícil é, de fato, recuperar. **Roteiro com marcos B0–B2 em `PLANO_DE_PESQUISA.md` §22.4.**
10. Contraexemplos: $R$ reconstrói só uma parte; Petz falha mas outro método funciona.

### 6.3 Numérica e empírica

11. ~~Hayden–Preskill com embaralhamento aleatório para mais de 4 qubits~~ feito até 8 qubits (SYK e Haar, `make bh-scale`); **falta** escalar além disso (custo $\sim4^n$; uma rodada exploratória $n=10$, só $(1,9)$ e $N=34$, foi **interrompida por custo** e ficou parcial, §7.61) e estimar a lei de erro com barras de erro.
12. Decodificar em **simulador com ruído** e, se houver acesso, em **hardware quântico**. É o único teste contra o mundo real.

### 6.4 A ponte com a física real (a maior lacuna)

13. **Fórmula de ilhas e *replica wormholes*:** a ligação entre o nosso "código" e a gravidade. Hoje é só mencionada.
14. **Justificar as três premissas** do 1.10. Parte disso pode nunca virar matemática e ser física.
15. **Firewalls (AMPS):** o argumento de que o interior e a radiação não podem ser independentes. Falta traduzir o debate para as hipóteses do projeto.
16. **O que é observável:** nenhum telescópio mede radiação de Hawking de buraco negro real. O que existe são análogos de laboratório e simulações em computador quântico (ver o plano, seção 13).
17. **Geometria emergente** (fase 8): sem enunciado preciso ainda.

### 6.5 Para este documento ficar completo

- [ ] Um capítulo sobre a **curva de Page** e o **tempo de Page**, em prosa, com as figuras de §7.1 e §7.4.
- [ ] Um capítulo sobre **Hayden–Preskill** ("o diário no buraco negro") em prosa.
- [ ] Um capítulo sobre a **dificuldade de decodificar**, quando a Parte 6.2 estiver pronta.
- [ ] Um capítulo sobre **ilhas e a ponte física**, quando o item 13 avançar.
- [ ] Perguntas de autoavaliação ao final de cada capítulo.
- [ ] Revisão por alguém sem formação em física, para testar se o texto é de fato autoexplicativo.

> **Regra de manutenção.** Como no `MATEMATICA.md`, toda mudança nos resultados do projeto atualiza as Partes 4 e 6 deste documento na mesma mudança.
