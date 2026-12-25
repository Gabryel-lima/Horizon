# Resultados da validação

Semente 2026, N=6. FAIL tipo T = bug; FAIL tipo H = hipótese refutada/N insuficiente.

| tipo | verificação | resultado | detalhe |
|---|---|---|---|
| T | dual_recovery_approx (HS) | PASS | max(erro/cota)=0.099 |
| T | dual_recovery_trace (traço) | PASS | max(erro/cota)=0.101 |
| T | approxBlind_step (min(\|E\|,√\|R'\|)) | PASS | max(ε'/(min(\|E\|,√\|R'\|)ε))=0.574 |
| T | approx_recovery_cptp_trace (canal CPTP, c=1/λmax) | PASS | max(erro/cota)=0.229 |
| T | traceNorm ≤ √n·‖·‖_F (TN4) | PASS | max(‖A‖₁/(√n‖A‖_F))=0.949 |
| T | Petz em Clifford: 1−F_e = 1−2^(−m) | PASS | 1−F_e(Petz) = 1−2^(−m) em Clifford: 45/45 |
| T | H15: Petz k=2: 1−F_e = 1−1/\|S\| | PASS | H15: 1−F_e = 1−1/\|S\| (k=2): 30/30 |
| T | H17: PTM(Petz∘N) = projeção no comutante de S | PASS | H17: PTM(Petz∘N) = projeção em S⊥: 28/28, erro máx 1.2e-14 |
| T | tableau simplético = unitária (HP Clifford) | PASS | tableau F₂ = unitária (ε₁∈{0,1}): 20/20 circuitos |
| H | H18: Λ_bb ≤ F(σ₊,σ₋) (códigos aproximados, k=1) | PASS | H18: máx(Λ_bb−F_a)=2.9e-15 em 144 pares (≤0: cota vale) |
| H | H20: ‖Λ(\|+⟩⟨−\|)‖₁ ≤ F(σ₊,σ₋) para toda recuperação (k=1) | PASS | H20: máx(‖Λ(\|+⟩⟨−\|)‖₁−F)=-3.7e-08, máx(Λ_bb−F)=-3.7e-08 em 960 pares×recuperações |
| H | H21: F_e ≤ (1+Σ_b min_{a⊥b} F_a)/4 (k=1) | PASS | H21: máx(F_e−B)=1.3e-15; folga máx B−F_e: Clifford 5.3e-09, perturbado 0.014, Haar 0.032 |
| H | H22: folga B−F_e(Petz) estabiliza em n_B (Haar, k=1) | PASS | H22: d=1: folga(3)=0.114, folga(5)=0.125; d=2: folga(3)=0.018, folga(5)=0.023 |
| H | H23: folga B−F_e(Petz) tem pico em d=1 (Haar, k=1) | PASS | H23: folga por d: d=0: 0.0000, d=1: 0.1177, d=2: 0.0179, d=3: 0.0024 |
| H | H24: Petz quase ótimo (ótimo−Petz<0,03), B frouxa (Haar, d=1) | PASS | H24: ótimo(LB)−Petz = 0.0006 (máx 0.0008); B−ótimo = 0.105 (6 códigos, d=1) |
| H | H29: Petz exatamente ótimo se \|E\|=2 (Haar, k=1) | PASS | H29: \|E\|=2: máx\|ótimo−Petz\|=1.6e-15 (8 códigos); controle \|E\|=4: 1.8e-06 |
| H | H31/H32: \|E\|=2, k=1 ≡ canal de Pauli; Petz ótimo (3 parâmetros) | PASS | H31: máx\|ótimo−Petz\|=1.3e-15 (22 p); H32: máx\|F_e(Haar)−F_e(V_p)\|=2.1e-15, min p=0.17 |
| H | H34: F_e ótima = max_ω F(J_c, 1/l⊗ω)² (tipo Bény–Oreshkov) | PASS | H34: máx\|F_e ótima − max_ω F²\|=1.0e-08 (10 códigos, k=1,2) |
| H | H43: V_p: Λ_b = F_a cosα (Cauchy–Schwarz); folga de B | PASS | H43: máx\|Λ_b−F_a cosα\|=8.9e-16 (300 p); B−F_e: mín 6.4e-05, média 0.025, máx 0.129; casos especiais 6e-17 |
| H | ε_HS(Haar) ~ \|R\|^{-1/2} | PASS | inclinação log–log de ε_HS vs \|R\| = -0.455 (esperado ≈ −0,5) |
| H | δ/ε² < 0,5 (termo linear de DR6) | PASS | max média δ/ε² = 0.279 (esperado < 0,5) |
| H | H6: ε₁ (traço) ~ \|R\|^{-1/2} | PASS | inclinação de ε₁ (traço, cota inf.) vs \|R\|, \|E\|=4: -0.496 (critério [−0,65, −0,35]) |
| H | H7: Clifford bimodal vs Haar concentrado (HP) | PASS | d=2: Haar ε₁=0.26±0.02; Clifford ε₁=0.20±0.41, frac(ε₁<0,05)=0.80 |
| H | H8: Clifford HP, patamar em profundidade | PASS | depth=0: f0=1.00, em {0,1}=1.00; depth=8: f0=0.93, em {0,1}=1.00; depth=64: f0=0.83, em {0,1}=1.00 |
| H | H9: vazamento Clifford independe de n_B; = contagem exata | PASS | H9 (exato n=4: 0.1691) n_B=3: 0.171; n_B=12: 0.178; n_B=48: 0.177 |
| H | H10: tempo de scrambling t*(n) | PASS | H10: inclinação de t*(n): 1.28 (critério [0,8; 1,5]); t*=[16, 36, 73, 185] |
| H | H11: patamar ≤ cota da união | PASS | H11: k=1,d=3: 0.041 ≤ 0.047; k=2,d=4: 0.057 ≤ 0.059 |
| H | H12/H14: ε_HS ~ 2^(−n_B/2) mas 1−F_e independe de n_B (Haar HP) | PASS | H12/H14: d=1: ε_HS(4)/ε_HS(3)=0.65, (1−F_e)(4)/(3)=0.98; d=2: ε_HS(4)/ε_HS(3)=0.70, (1−F_e)(4)/(3)=1.18 |
| H | H16: HP Haar k=2, independência de n_B | PASS | H16 (k=2,d=2): ε_HS razão=0.63, (1−F_e) razão=1.02 |
| H | norma em traço nulo = √(⌊e²/2⌋/e) | PASS | \|E\|=2: 1.0000 vs 1.0000; \|E\|=3: 1.1547 vs 1.1547; \|E\|=7: 1.8516 vs 1.8516 |
| H | HS engana: ε_HS→0 mas ε₁≥1 | PASS | ε_HS=0.354, ε₁≥1.000 (HS engana) |
| H | c=τ⁻¹ inadmissível em Haar (λmax(Q)>τ) | PASS | λ_max(Q)/τ médio=1.322 (>1: c=τ⁻¹ NÃO é admissível em Haar) |
