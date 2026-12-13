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
else ifeq ($(shell test -t 1 && echo 1),1)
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
	@printf "$(C_DIM)Uso:$(C_RESET) make $(C_CYAN)<alvo>$(C_RESET) [VAR=valor]\n"
	@awk 'BEGIN { FS = ":.*## " } \
	  /^##@/ { printf "\n$(C_BOLD)$(C_YEL)%s$(C_RESET)\n", substr($$0, 5); next } \
	  /^[a-zA-Z0-9_.-]+:.*## / { printf "  $(C_CYAN)%-16s$(C_RESET) %s\n", $$1, $$2 }' $(MAKEFILE_LIST)
	@printf "\n$(C_BOLD)$(C_YEL)Variáveis$(C_RESET)\n"
	@printf "  $(C_GREEN)%-16s$(C_RESET) %s $(C_DIM)(padrão: %s)$(C_RESET)\n" \
	  "FILE"       "arquivo .lean usado por make check" "$(FILE)" \
	  "PYTHON"     "interpretador Python para criar a venv"       "$(PYTHON)" \
	  "MIN_RAM_GB" "RAM livre mínima para builds pesados"         "$(MIN_RAM_GB)" \
	  "NO_COLOR"   "defina (ex.: NO_COLOR=1) para desligar cores" "—"
	@printf "\n$(C_DIM)Primeira vez? Rode:$(C_RESET) $(C_BOLD)make setup$(C_RESET)\n\n"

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

.PHONY: bh-data
bh-data: ## Evaporação passo a passo em lote (CPU paralela), salva JSON: make bh-data NBS="3 4 5" TAUS="10" N=20 OUT=data/bh_sim/h59.json
	$(call say,Simulador de evaporação (bh_run.py) -> $(or $(OUT),data/bh_sim/run.json))
	cd experiments/bh_sim && OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 PYTHONPATH=../petz_numerics $(PYTHON) bh_run.py \
	  --nbs $(or $(NBS),3 4 5) --taus $(or $(TAUS),10) --n $(or $(N),20) \
	  --seed $(or $(SEED),5911) --workers $(or $(WORKERS),0) --out ../../$(or $(OUT),data/bh_sim/run.json)

.PHONY: bh-scale
bh-scale: ## Lei de escala de 1-F_e(d) (H61), SYK em n=7,8; salva JSON: make bh-scale N=16 OUT=data/bh_sim/scale.json
	$(call say,Lei de escala (bh_scale.py) -> $(or $(OUT),data/bh_sim/scale.json))
	cd experiments/bh_sim && OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 PYTHONPATH=../petz_numerics $(PYTHON) bh_scale.py \
	  --n $(or $(N),16) --out ../../$(or $(OUT),data/bh_sim/scale.json)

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

$(VPY): requirements.txt
	$(call say,Criando venv em $(VENV))
	$(PYTHON) -m venv $(VENV)
	$(VPY) -m pip install --upgrade pip
	$(VPY) -m pip install -r requirements.txt
	@touch $(VPY)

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
##@ Limpeza
# ═════════════════════════════════════════════════════════════════════════════

.PHONY: clean
clean: lean-clean py-clean ## Limpa builds e venv (mantém o cache do Mathlib)
