"""Verificador estrutural de matemática nos .md (regra de CLAUDE.md, "Matemática em LaTeX/Markdown").

Varre README.md, PLANO_DE_PESQUISA.md e docs/*.md. Checa, fora de blocos de código:
(1) `$` e `$$` pareados; (2) chaves e \\left/\\right balanceados em cada expressão; (3) nenhum `|` cru nem `\\\\`
dentro de math em linha de tabela; (4) nenhuma macro que o MathJax do GitHub não aceita.
Limite: é checagem **estrutural**, não renderiza; a verificação visual continua obrigatória.
Uso: `python tests/test_markdown_math.py` (lista tudo) ou `pytest tests/test_markdown_math.py`.
"""
from __future__ import annotations

import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
ARQUIVOS = [ROOT / "README.md", ROOT / "PLANO_DE_PESQUISA.md", *sorted((ROOT / "docs").glob("*.md"))]
PROIBIDAS = re.compile(r"\\(newcommand|renewcommand|usepackage|DeclareMathOperator|label|ref|eqref|def)\b")


def _sem_codigo(texto: str) -> list[tuple[int, str]]:
    """Linhas fora de blocos ``` e sem trechos `inline code`."""
    out, em_bloco = [], False
    for i, lin in enumerate(texto.split("\n"), 1):
        if lin.lstrip().startswith("```"):
            em_bloco = not em_bloco
            continue
        if not em_bloco:
            out.append((i, re.sub(r"`[^`]*`", "", lin)))
    return out


def _expressoes(linhas: list[tuple[int, str]]):
    """Gera (linha_inicial, texto_math, em_tabela, bloco) para `$$...$$` (multilinha) e `$...$`."""
    erros, i = [], 0
    while i < len(linhas):
        n, lin = linhas[i]
        if lin.strip() == "$$":
            j = i + 1
            while j < len(linhas) and linhas[j][1].strip() != "$$":
                j += 1
            if j >= len(linhas):
                erros.append((n, "`$$` aberto sem fechamento"))
                break
            yield n, " ".join(l for _, l in linhas[i + 1:j]), False, True
            i = j + 1
            continue
        tab = lin.lstrip().startswith("|")
        s = lin.replace(r"\$", "")
        if s.count("$") % 2:
            erros.append((n, "número ímpar de `$` na linha"))
        for m in re.finditer(r"\$\$(.+?)\$\$|\$([^$]+)\$", s):
            yield n, m.group(1) or m.group(2), tab, False
        i += 1
    for e in erros:
        yield e[0], e[1], None, None


def verificar(path: Path) -> list[str]:
    probs = []
    for n, expr, tab, bloco in _expressoes(_sem_codigo(path.read_text(encoding="utf-8"))):
        if tab is None:
            probs.append(f"{path.name}:{n}: {expr}")
            continue
        sem = re.sub(r"\\[{}|]", "", expr)
        if sem.count("{") != sem.count("}"):
            probs.append(f"{path.name}:{n}: chaves desbalanceadas em ${expr[:50]}$")
        if len(re.findall(r"\\left\b", expr)) != len(re.findall(r"\\right\b", expr)):
            probs.append(f"{path.name}:{n}: \\left/\\right desbalanceados em ${expr[:50]}$")
        if PROIBIDAS.search(expr):
            probs.append(f"{path.name}:{n}: macro não suportada em ${expr[:50]}$")
        if tab and (re.search(r"(?<!\\)\|", re.sub(r"\\\|", "", expr)) or "\\\\" in expr):
            probs.append(f"{path.name}:{n}: `|` ou `\\\\` dentro de math em tabela: ${expr[:50]}$")
    return probs


def test_markdown_math_estrutural():
    probs = [p for f in ARQUIVOS if f.exists() for p in verificar(f)]
    assert not probs, "\n".join(probs[:40]) + f"\n({len(probs)} problemas)"


if __name__ == "__main__":
    todos = [p for f in ARQUIVOS if f.exists() for p in verificar(f)]
    print("\n".join(todos) or "ok: nenhum problema estrutural")
    sys.exit(1 if todos else 0)
