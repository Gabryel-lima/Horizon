# Auditoria: Lean-QuantumInfo → Physlib (marco M0)

**Data:** 2026-11-30
**Objetivo:** decidir se o Horizon reaproveita uma biblioteca existente de informação quântica em Lean ou constrói a Fase 1 do zero.

## 1. Situação do projeto (FACT, verificado nos repositórios)

- O *Lean-QuantumInfo* (A. Meiburg, MIT) está **congelado**. Desde março de 2026 ele faz parte do **Physlib** (`leanprover-community/physlib`, antigo PhysLean/HEPLean), e o desenvolvimento continua lá. O README do repositório antigo diz isso explicitamente.
- Physlib, último commit auditado: `32583edf` (2026-11-30).
  - Licença: **Apache-2.0**.
  - Toolchain: **Lean v4.36.0**. Mathlib: **v4.36.0**. São as **mesmas versões do Horizon**, então não há conflito de dependência.
  - `QuantumInfo/`: 82 arquivos `.lean`, com só **6 ocorrências de `sorry`**, em `ForMathlib/HermitianMat/CFC.lean`, `ForMathlib/Misc.lean` e `ClassicalInfo/Capacity.lean`.
- O repositório antigo (Lean v4.28) tinha 61 `sorry`. A versão no Physlib está bem mais completa.

## 2. O que o Physlib já tem e corresponde ao plano

| Necessidade do plano | No Physlib | Observação |
|---|---|---|
| Estados (ρ ≥ 0, Tr ρ = 1) | `MState` (`States/Mixed/MState.lean`) | |
| Traço parcial | `MState.traceLeft`, `MState.traceRight`, e versões para `Matrix` e `HermitianMat` | Inclui `traceLeft_kron`: Tr_A(A ⊗ B) = Tr(A)·B |
| Canais CPTP | `CPTPMap` e a hierarquia `CPMap`, `TPMap`, `PTPMap`... | |
| Dual (imagem de Heisenberg, 𝒩†) | `Channels/Dual.lean` | Necessário para o mapa de Petz |
| Dilatação unitária (estilo Stinespring) | `CPTPMap.purify`, `purify_IsUnitary`, `purify_trace` | Ponto de partida para o canal complementar |
| Entropia de von Neumann | `Sᵥₙ`, `Sᵥₙ_pure_complement` (S(A) = S(B) para estado puro) | O teste `test_purity_implies_equal_entropies` checa esse mesmo fato numericamente |
| Entropia relativa | `qRelEntropy` (𝐃), Rényi sanduíche `D̃_α` | |
| **DPI** (processamento de dados) | `sandwichedRenyiEntropy_DPI` (α ≥ 1; α = 1 é a entropia relativa de Umegaki) | Era o "P5" do plano. Estado de prova: ver seção 4 |
| **Subaditividade forte** | `Sᵥₙ_strong_subadditivity` | Ver seção 4 |
| Fidelidade, distância de traço | `States/Mixed/Fidelity.lean`, `TraceDistance.lean` | Métricas de erro da Fase 0 |

## 3. O que falta (oportunidade de contribuição)

Nenhuma ocorrência de: **mapa de Petz**, **Knill–Laflamme**, **canal complementar** como definição própria, **recuperação** e **isometria de código** no sentido do Teorema 1.

Ou seja, o núcleo do Horizon (Lema 0, Teorema 1, Petz P1–P4) **não existe** no Physlib. Esses são exatamente os pontos em que o Horizon pode gerar algo útil para outras pessoas.

## 4. Verificação de axiomas

Método: compilar os módulos `QuantumInfo.Entropy.SSA`, `QuantumInfo.Entropy.DPI` e `QuantumInfo.Channels.CPTP` (Physlib `32583edf`, sem o cache do Physlib, só o da Mathlib; cerca de 5 min) e rodar `#print axioms`:

```
'sandwichedRenyiEntropy_DPI' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sᵥₙ_strong_subadditivity'   depends on axioms: [propext, Classical.choice, Quot.sound]
'CPTPMap.purify_trace'       depends on axioms: [propext, Classical.choice, Quot.sound]
```

**Resultado:** nenhum depende de `sorryAx`. A DPI (inclusive α = 1, entropia relativa de Umegaki), a subaditividade forte e a dilatação unitária estão **provadas por completo**, usando só os três axiomas padrão do Lean/Mathlib. `THEOREM` (no Physlib).

**Consequência para o plano:** o "P5" (teorema de Petz, direção difícil), que o plano tratava como hipótese nomeada por depender de DPI/Lieb, passa a ter a base pronta. Ainda precisa ser provado, mas a infraestrutura pesada já existe.

## 5. Decisão recomendada

1. **Adotar o Physlib como dependência** (`[[require]] name = "physlib"`), fixando um commit. As versões já coincidem.
2. Não reimplementar estados, canais, traço parcial ou entropia. A Fase 1 do plano passa de "construir" para "aprender a API do Physlib".
3. Escrever o Lema 0, o Teorema 1 e os lemas de Petz **em cima** das definições do Physlib. Se ficarem bons, eles podem virar PRs para o próprio Physlib.
4. **Regras do Physlib para contribuições com IA** (`AI-POLICY.md`): o autor humano responde por cada linha, verifica pessoalmente as referências bibliográficas e conduz toda a comunicação com os revisores (não um agente). Na prática, uma contribuição só faz sentido quando **você** entende e consegue defender cada passo da prova. Isso reforça o motivo de você fazer o Lema 0 por conta própria.

**Custo:** compilar o Physlib do zero é demorado. O projeto tem cache próprio em `lake-cache.physlib.io`, que hoje não está liberado na rede do ambiente.

## 6. Atualização (2026-12-13): o que a DPI do Physlib dá, e o que não dá, para o P5/P6

Reauditado no commit `9dca6d9` do Physlib (Lean e Mathlib `v4.36.0`, iguais aos do Horizon). Leitura direta do código, sem compilar o Physlib.

**FACT (lido no código):**
- `sandwichedRenyiEntropy_DPI (hα : 1 ≤ α) (ρ σ : MState d₁) (Φ : CPTPMap d₁ d₂) : D̃_α(Φ ρ‖Φ σ) ≤ D̃_α(ρ‖σ)` está em `QuantumInfo/Entropy/DPI.lean` (prova de Frank–Lieb / Leditzky–Rouzé–Datta; para α = 1 é a entropia relativa de Umegaki).
- Uma busca por `petz`, `recoverab` e `sufficien` em `QuantumInfo/` **não** acha nada que seja o mapa de Petz, suficiência ou recuperação. Os `sorry` restantes (`ForMathlib/HermitianMat/CFC.lean`, `ForMathlib/Misc.lean`, `ClassicalInfo/Capacity.lean`) não estão no caminho da DPI.
- O Horizon **não** depende do Physlib hoje (`lakefile.toml` só pede o Mathlib), e usa `Matrix … ℂ` cru, não `MState`/`CPTPMap`.

**INFERÊNCIA (raciocínio, não verificado em Lean):** a DPI **não implica** o P5. O P5 é a *igualdade*: $D(\rho\|\sigma)=D(\mathcal N\rho\|\mathcal N\sigma)\Rightarrow\mathcal R_{\sigma,\mathcal N}\mathcal N(\rho)=\rho$ (Petz). Isso exige o caso de igualdade na prova da DPI (desigualdade de Jensen para operadores, ou a desigualdade reforçada de Junge–Renner–Sutter–Wilde–Winter, que dá P5 e P6 de uma vez, com interpolação complexa). A DPI do Physlib só dá o sentido "$\le$" e **não** expõe o caso de igualdade; usá-la como caixa-preta não basta.

**Decisão sobre o plano (itens do P5/P6):**
1. **Não** adotar o Physlib agora. Custo: compilar o Physlib (cache `lake-cache.physlib.io` bloqueado na rede do ambiente), reescrever a ponte `Matrix ↔ MState/CPTPMap`, e ainda assim faltaria o caso de igualdade. O ganho para o Teorema 1 é nulo (já provado sem DPI).
2. **P5 e P6 entram como hipóteses explícitas** (como o plano já prevê), nunca como `axiom`: por exemplo, uma proposição `PetzEquality σ 𝒩` ("igualdade na DPI implica `ℛ𝒩 = id` no suporte"), passada como argumento dos teoremas que a usarem.
3. Para o **caso aproximado**, o caminho mais curto em Lean provavelmente **não** passa por entropia: é a versão *operacional* (Knill–Laflamme aproximado, Bény–Oreshkov), em norma de traço/diamante, via o próprio complemento (`‖𝒩ᶜ(ρ) − Tr(ρ)ω‖`). É álgebra linear e já temos a infraestrutura de Kraus/Gram. É a próxima etapa recomendada.
4. Se o objetivo virar contribuir ao Physlib, o Petz P1–P4 + Teorema 1 + estrutura de Harlow já são material para um PR lá (sujeito à `AI-POLICY.md`: o autor humano deve entender e defender cada prova).
