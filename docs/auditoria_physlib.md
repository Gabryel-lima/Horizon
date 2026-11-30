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

Método: compilar os módulos relevantes e rodar `#print axioms` nos teoremas principais.

**Pendente.** A compilação do Physlib ainda está em andamento. Até lá, a ausência de `sorry` nos arquivos de DPI e SSA é só uma constatação textual (`grep`), não uma verificação: um teorema pode herdar `sorryAx` de um lema importado de outro arquivo.

## 5. Decisão recomendada

1. **Adotar o Physlib como dependência** (`[[require]] name = "physlib"`), fixando um commit. As versões já coincidem.
2. Não reimplementar estados, canais, traço parcial ou entropia. A Fase 1 do plano passa de "construir" para "aprender a API do Physlib".
3. Escrever o Lema 0, o Teorema 1 e os lemas de Petz **em cima** das definições do Physlib. Se ficarem bons, eles podem virar PRs para o próprio Physlib.
4. **Regras do Physlib para contribuições com IA** (`AI-POLICY.md`): o autor humano responde por cada linha, verifica pessoalmente as referências bibliográficas e conduz toda a comunicação com os revisores (não um agente). Na prática, uma contribuição só faz sentido quando **você** entende e consegue defender cada passo da prova. Isso reforça o motivo de você fazer o Lema 0 por conta própria.

**Custo:** compilar o Physlib do zero é demorado. O projeto tem cache próprio em `lake-cache.physlib.io`, que hoje não está liberado na rede do ambiente.
