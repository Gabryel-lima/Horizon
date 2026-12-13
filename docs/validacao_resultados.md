# Resultados da validação

Semente 2026, N=6. FAIL tipo T = bug; FAIL tipo H = hipótese refutada/N insuficiente.

| tipo | verificação | resultado | detalhe |
|---|---|---|---|
| T | dual_recovery_approx (HS) | PASS | max(erro/cota)=0.099 |
| T | dual_recovery_trace (traço) | PASS | max(erro/cota)=0.101 |
| T | approxBlind_step (min(\|E\|,√\|R'\|)) | PASS | max(ε'/(min(\|E\|,√\|R'\|)ε))=0.574 |
| T | approx_recovery_cptp_trace (canal CPTP, c=1/λmax) | PASS | max(erro/cota)=0.229 |
| T | traceNorm ≤ √n·‖·‖_F (TN4) | PASS | max(‖A‖₁/(√n‖A‖_F))=0.949 |
| H | ε_HS(Haar) ~ \|R\|^{-1/2} | PASS | inclinação log–log de ε_HS vs \|R\| = -0.455 (esperado ≈ −0,5) |
| H | δ/ε² < 0,5 (termo linear de DR6) | PASS | max média δ/ε² = 0.279 (esperado < 0,5) |
| H | H6: ε₁ (traço) ~ \|R\|^{-1/2} | PASS | inclinação de ε₁ (traço, cota inf.) vs \|R\|, \|E\|=4: -0.496 (critério [−0,65, −0,35]) |
| H | H7: Clifford bimodal vs Haar concentrado (HP) | PASS | d=2: Haar ε₁=0.26±0.02; Clifford ε₁=0.20±0.41, frac(ε₁<0,05)=0.80 |
| H | H8: Clifford HP, patamar em profundidade | PASS | depth=0: f0=1.00, em {0,1}=1.00; depth=8: f0=0.93, em {0,1}=1.00; depth=64: f0=0.83, em {0,1}=1.00 |
| H | norma em traço nulo = √(⌊e²/2⌋/e) | PASS | \|E\|=2: 1.0000 vs 1.0000; \|E\|=3: 1.1547 vs 1.1547; \|E\|=7: 1.8516 vs 1.8516 |
| H | HS engana: ε_HS→0 mas ε₁≥1 | PASS | ε_HS=0.354, ε₁≥1.000 (HS engana) |
| H | c=τ⁻¹ inadmissível em Haar (λmax(Q)>τ) | PASS | λ_max(Q)/τ médio=1.322 (>1: c=τ⁻¹ NÃO é admissível em Haar) |
