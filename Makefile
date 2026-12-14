# ─────────────────────────────────────────────────────────────────────────────
#  Horizon — ambiente reprodutível (Lean 4 + Mathlib e Python)
#  Use `make help` para ver todos os alvos.
# ─────────────────────────────────────────────────────────────────────────────

SHELL        := /usr/bin/env bash
.DEFAULT_GOAL := help

# ── Configuração ─────────────────────────────────────────────────────────────
PYTHON       ?= python3
VENV         ?= .venv
VPY          := $(VENV)/bin/python
LAKE         ?= lake
ELAN_BIN     := $(HOME)/.elan/bin
export PATH  := $(ELAN_BIN):$(PATH)

FILE         ?= Horizon/Exercises/KroneckerIdentidade.lean
MIN_RAM_GB   ?= 3

# ── Cores (desligadas se a saída não for um terminal ou NO_COLOR estiver definido)
ifneq ($(NO_COLOR),)
  COLOR := 0
else ifneq ($(MAKE_TERMOUT),)                  # make >= 4.1 define MAKE_TERMOUT se a saída é um terminal ($(shell test -t 1) não serve: lá dentro a saída é um pipe)
  COLOR := 1
else
  COLOR := 0
endif

ifeq ($(COLOR),1)
  C_RESET := \033[0m
  C_BOLD  := \033[1m
  C_DIM   := \033[2m
  C_CYAN  := \033[36m
  C_GREEN := \033[32m
  C_YEL   := \033[33m
  C_MAG   := \033[35m
  C_BLUE  := \033[34m
  C_RED   := \033[31m
endif

define say
	@printf "$(C_BOLD)$(C_CYAN)▶ %s$(C_RESET)\n" "$(1)"
endef

# ═════════════════════════════════════════════════════════════════════════════
##@ Ajuda
# ═════════════════════════════════════════════════════════════════════════════

.PHONY: help
help: ## Mostra esta ajuda
	@printf "\n$(C_BOLD)$(C_MAG)Horizon$(C_RESET) $(C_DIM)— Lean 4 + Mathlib · Python$(C_RESET)\n"
	@printf "$(C_DIM)Uso:$(C_RESET) make $(C_CYAN)<alvo>$(C_RESET) [$(C_GREEN)VAR$(C_RESET)=valor]\n"
	@printf "$(C_DIM)Legenda:$(C_RESET) $(C_BOLD)TÓPICO$(C_RESET) (cada um com sua cor) · alvo na cor do tópico · $(C_GREEN)VARIÁVEL$(C_RESET) · $(C_DIM)descrição/exemplo$(C_RESET)\n"
	@awk 'BEGIN { FS = ":.*## "; n = split("$(C_YEL) $(C_CYAN) $(C_GREEN) $(C_MAG) $(C_BLUE) $(C_RED)", cor, " "); i = 0 } \
	  /^##@/ { c = cor[(i++ % n) + 1]; printf "\n$(C_BOLD)%s▌ %s$(C_RESET)\n", c, substr($$0, 5); next } \
	  /^[a-zA-Z0-9_.-]+:.*## / { k = index($$2, ": make "); desc = (k > 0) ? substr($$2, 1, k - 1) : $$2; ex = (k > 0) ? substr($$2, k + 2) : ""; \
	    printf "  %s%-12s$(C_RESET) %s", c, $$1, desc; if (ex != "") printf "\n  %14s$(C_DIM)%s$(C_RESET)", "", ex; printf "\n" }' $(MAKEFILE_LIST)
	@printf "\n$(C_BOLD)$(C_GREEN)▌ Variáveis$(C_RESET)\n"
	@printf "  $(C_GREEN)%-12s$(C_RESET) %s $(C_DIM)(padrão: %s)$(C_RESET)\n" \
	  "FILE"       "arquivo .lean usado por make check" "$(FILE)" \
	  "PYTHON"     "interpretador Python para criar a venv"       "$(PYTHON)" \
	  "MIN_RAM_GB" "RAM livre mínima para builds pesados"         "$(MIN_RAM_GB)" \
	  "NO_COLOR"   "defina (ex.: NO_COLOR=1) para desligar cores" "—" \
	  "WORKERS"    "bh-*: processos na CPU (0 = todos)"           "0" \
	  "THREADS"    "bh-*: threads de BLAS por processo"           "1" \
	  "DEVICE"     "bh-*: cpu | gpu | auto"                       "cpu" \
	  "PLOT"       "bh-*: PLOT=0 não gera o PNG"                  "1" \
	  "N / OUT"    "bh-*: instâncias por caso / arquivo JSON"     "20 · 16 / data/bh_sim/*.json"
	@printf "\n$(C_DIM)Primeira vez? Rode:$(C_RESET) $(C_BOLD)make setup$(C_RESET)  $(C_DIM)· GPU:$(C_RESET) $(C_BOLD)make gpu-setup$(C_RESET)\n\n"

# ═════════════════════════════════════════════════════════════════════════════
##@ Ambiente
# ═════════════════════════════════════════════════════════════════════════════

.PHONY: setup
setup: lean-setup py-setup ## Configura tudo: Lean + Mathlib e Python
	$(call say,Ambiente pronto. Tente: make check && make test)

.PHONY: doctor
doctor: ## Diagnostica o ambiente (versões, RAM, cache do Mathlib)
	$(call say,Diagnóstico)
	@printf "  toolchain pedida : %s\n" "$$(cat lean-toolchain)"
	@command -v elan >/dev/null && printf "  elan             : $(C_GREEN)ok$(C_RESET) (%s)\n" "$$(elan --version | head -1)" \
	  || printf "  elan             : $(C_RED)ausente$(C_RESET) → make elan\n"
	@command -v $(LAKE) >/dev/null && printf "  lake             : $(C_GREEN)ok$(C_RESET) (%s)\n" "$$($(LAKE) --version 2>&1 | head -1)" \
	  || printf "  lake             : $(C_RED)ausente$(C_RESET)\n"
	@[ -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean ] \
	  && printf "  Mathlib (build)  : $(C_GREEN)ok$(C_RESET)\n" \
	  || printf "  Mathlib (build)  : $(C_YEL)não encontrado$(C_RESET) → make lean-cache\n"
	@[ -x $(VPY) ] && printf "  venv Python      : $(C_GREEN)ok$(C_RESET) (%s)\n" "$$($(VPY) --version)" \
	  || printf "  venv Python      : $(C_YEL)ausente$(C_RESET) → make py-setup\n"
	@printf "  RAM disponível   : %s GB\n" "$$(free -g | awk '/^Mem|^Mem\./ {print $$7}')"

# ═════════════════════════════════════════════════════════════════════════════
##@ Lean 4 + Mathlib
# ═════════════════════════════════════════════════════════════════════════════

.PHONY: elan
elan: ## Instala o elan (gerenciador de toolchains do Lean), se faltar
	@if command -v elan >/dev/null; then \
	  printf "$(C_GREEN)elan já instalado.$(C_RESET)\n"; \
	else \
	  printf "$(C_YEL)Instalando elan (script oficial)…$(C_RESET)\n"; \
	  curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh \
	    | sh -s -- -y --default-toolchain none; \
	fi

.PHONY: lean-setup
lean-setup: elan lean-deps lean-cache ## Toolchain + dependências + Mathlib pré-compilada

.PHONY: lean-deps
lean-deps: ## Baixa as dependências do lake (respeita lake-manifest.json)
	$(call say,Resolvendo dependências do lake)
	$(LAKE) update --keep-toolchain 2>/dev/null || $(LAKE) resolve-deps

.PHONY: lean-cache
lean-cache: ## Baixa o Mathlib pré-compilado (evita horas de build e RAM)
	$(call say,Baixando cache do Mathlib)
	$(LAKE) exe cache get

.PHONY: build
build: ## Compila a biblioteca Horizon (checa RAM antes)
	@free_gb=$$(free -g | awk '/^Mem/ {print $$7}'); \
	if [ "$$free_gb" -lt "$(MIN_RAM_GB)" ]; then \
	  printf "$(C_RED)RAM disponível ($$free_gb GB) < $(MIN_RAM_GB) GB.$(C_RESET) Feche programas ou use MIN_RAM_GB=0.\n"; exit 1; \
	fi
	$(call say,lake build)
	$(LAKE) build

.PHONY: check
check: ## Compila um arquivo avulso: make check FILE=Horizon/.../X.lean
	$(call say,Verificando $(FILE))
	$(LAKE) env lean "$(FILE)"

.PHONY: sorries
sorries: ## Lista `sorry` restantes no código Lean
	@grep -rn --include='*.lean' -E '\bsorry\b' Horizon Horizon.lean \
	  | grep -v -E '^\S+:[0-9]+:\s*(--|/-)' \
	  && printf "$(C_YEL)↑ sorries encontrados$(C_RESET)\n" \
	  || printf "$(C_GREEN)Nenhum sorry.$(C_RESET)\n"

.PHONY: lean-clean
lean-clean: ## Apaga só o build do Horizon (mantém o Mathlib baixado)
	rm -rf .lake/build

# ═════════════════════════════════════════════════════════════════════════════
##@ Python
# ═════════════════════════════════════════════════════════════════════════════

# `.venv/bin/python` é um symlink para o Python do sistema (não dá para `touch`); usa-se um carimbo.
$(VENV)/.stamp: requirements.txt
	$(call say,Criando venv em $(VENV))
	$(PYTHON) -m venv $(VENV)
	$(VPY) -m pip install --upgrade pip
	$(VPY) -m pip install -r requirements.txt
	@touch $@

$(VPY): $(VENV)/.stamp

.PHONY: py-setup
py-setup: $(VPY) ## Cria a venv e instala requirements.txt

.PHONY: test
test: $(VPY) ## Roda os testes Python (pytest)
	$(VPY) -m pytest -q

.PHONY: page-curve
page-curve: $(VPY) ## Gera experiments/page_curve/page_curve.png
	$(VPY) experiments/page_curve/page_curve.py

.PHONY: validate
validate: $(VPY) ## Roda o roteiro de validação (cotas provadas + hipóteses) e grava docs/validacao_resultados.md
	$(VPY) experiments/validation/run_validation.py --N 6 --write

.PHONY: figures
figures: $(VPY) ## Gera as figuras de docs/figuras/
	$(VPY) experiments/figures/make_figures.py
	$(VPY) experiments/figures/make_figures_leigos.py

.PHONY: exemplars
exemplars: $(VPY) ## Roda os exemplares semiclássicos
	$(VPY) experiments/semiclassical/exemplars.py

.PHONY: py-clean
py-clean: ## Remove a venv e caches do Python
	rm -rf $(VENV) .pytest_cache
	find . -name __pycache__ -type d -not -path './.lake/*' -prune -exec rm -rf {} +

# ═════════════════════════════════════════════════════════════════════════════
##@ Simulação do buraco negro (CPU/GPU, com barra de progresso e gráfico)
# ═════════════════════════════════════════════════════════════════════════════

# Variáveis comuns (valem para bh-data e bh-scale):
#   WORKERS  processos na CPU (0 = todos)      THREADS  threads de BLAS por processo (padrão 1; ver `make help`)
#   DEVICE   cpu | gpu | auto (padrão cpu)     PLOT=0   não gera o PNG
BH_ENV  = OMP_NUM_THREADS=$(or $(THREADS),1) OPENBLAS_NUM_THREADS=$(or $(THREADS),1) MKL_NUM_THREADS=$(or $(THREADS),1) PYTHONPATH=../petz_numerics
BH_COMMON = --workers $(or $(WORKERS),0) --device $(or $(DEVICE),cpu) $(if $(filter 0,$(PLOT)),--no-plot)

.PHONY: bh-data
bh-data: | $(VPY) ## Evaporação passo a passo (§7.59) → JSON + PNG: make bh-data NBS="3 4 5" TAUS="10" N=20 WORKERS=4 DEVICE=auto OUT=data/bh_sim/h59.json
	$(call say,Evaporação passo a passo (bh_run.py) -> $(or $(OUT),data/bh_sim/run.json))
	cd experiments/bh_sim && $(BH_ENV) ../../$(VPY) bh_run.py \
	  --nbs $(or $(NBS),3 4 5) --taus $(or $(TAUS),10) --n $(or $(N),20) \
	  --seed $(or $(SEED),5911) $(BH_COMMON) --out ../../$(or $(OUT),data/bh_sim/run.json)

.PHONY: bh-scale
bh-scale: | $(VPY) ## Lei de escala de 1-F_e(d) (H61), SYK n=7,8 → JSON + PNG: make bh-scale N=16 DEVICE=gpu CONFIGS="1:9" DMAX=7 RESUME=1 OUT=data/bh_sim/scale.json
	$(call say,Lei de escala (bh_scale.py) -> $(or $(OUT),data/bh_sim/scale.json))
	cd experiments/bh_sim && $(BH_ENV) ../../$(VPY) bh_scale.py \
	  --n $(or $(N),16) $(BH_COMMON) $(if $(CONFIGS),--configs $(CONFIGS)) $(if $(DMAX),--dmax $(DMAX)) $(if $(RESUME),--resume) \
	  --out ../../$(or $(OUT),data/bh_sim/scale.json)

.PHONY: bh-plot
bh-plot: | $(VPY) ## Refaz o gráfico de um JSON já gerado: make bh-plot KIND=run|scale|scale-parcial JSON=data/bh_sim/run.json
	cd experiments/bh_sim && ../../$(VPY) bh_plot.py $(or $(KIND),run) ../../$(or $(JSON),data/bh_sim/run.json)

.PHONY: gpu-setup
gpu-setup: | $(VPY) ## Instala o CuPy (GPU NVIDIA, CUDA 13) na venv e testa a GPU
	$(call say,Instalando CuPy em $(VENV))
	$(VPY) -m pip install -r requirements-gpu.txt
	$(VPY) -c "import sys; sys.path.insert(0,'experiments/bh_sim'); import bh_backend as b; print('GPU OK:', b.get_xp('gpu')[1])"

.PHONY: bh-bench
bh-bench: | $(VPY) ## Compara CPU x GPU no SYK (tempo por n): make bh-bench NS="6 7 8"
	cd experiments/bh_sim && $(BH_ENV) ../../$(VPY) bh_bench.py $(or $(NS),6 7 8)

# ═════════════════════════════════════════════════════════════════════════════
##@ Limpeza
# ═════════════════════════════════════════════════════════════════════════════

.PHONY: clean
clean: lean-clean py-clean ## Limpa builds e venv (mantém o cache do Mathlib)
