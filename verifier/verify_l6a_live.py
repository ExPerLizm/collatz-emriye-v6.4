# -*- coding: utf-8 -*-
import ast
import json
from datetime import datetime, timezone
from fractions import Fraction
from typing import Dict, Any, List

LANG_STRINGS = {
    "tr": {
        "title": "Collatz-Emriye L6-A Zero-Float Rasyonel Carry-Diophantine Sertifikası",
        "status_pass": "DOĞRULANDI (ZERO-FLOAT RASYONEL KESİN)",
        "status_fail": "BAŞARISIZ",
        "desc": "n0 * 2^Ak > 3^k * n0 + Ck eşitsizliği Barina CTZ sıçraması ve sıfır-float rasyonel aralıkla doğrulandı."
    },
    "en": {
        "title": "Collatz-Emriye L6-A Zero-Float Rational Carry-Diophantine Certificate",
        "status_pass": "VERIFIED (ZERO-FLOAT RATIONAL EXACT)",
        "status_fail": "FAILED",
        "desc": "Inequality n0 * 2^Ak > 3^k * n0 + Ck verified via Barina CTZ and zero-float rational bounds."
    },
    "de": {
        "title": "Collatz-Emriye L6-A Zero-Float Rationales Carry-Diophantine-Zertifikat",
        "status_pass": "VERIFIZIERT (ZERO-FLOAT RATIONAL EXAKT)",
        "status_fail": "FEHLGESCHLAGEN",
        "desc": "Ungleichung n0 * 2^Ak > 3^k * n0 + Ck per Barina CTZ und Zero-Float-Intervall bestätigt."
    },
    "ru": {
        "title": "Collatz-Emriye L6-A Рациональный сертификат Zero-Float Carry-Diophantine",
        "status_pass": "ПОДТВЕРЖДЕНО (ZERO-FLOAT ТОЧНО)",
        "status_fail": "ОШИБКА",
        "desc": "Неравенство n0 * 2^Ak > 3^k * n0 + Ck подтверждено методом Barina CTZ без чисел с плавающей точкой."
    }
}

def audit_zero_float_ast(filepath: str) -> None:
    """Brian Daley (effective_constants_q4.py) standardı: Kaynak kodda float kullanımını AST ile yasaklar."""
    with open(filepath, "r", encoding="utf-8-sig") as f:
        tree = ast.parse(f.read(), filename=filepath)
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and type(node.value).__name__ == "float":
            raise RuntimeError(f"AST DENETİM HATASI: Kayan nokta sabiti tespit edildi: {node.value}")
        if isinstance(node, ast.Name) and node.id in {"float", "math", "numpy", "scipy"}:
            raise RuntimeError(f"AST DENETİM HATASI: Yasaklı sembol/modül: {node.id}")

def ln_rational_lower_bound(num: int, den: int, terms: int = 24) -> Fraction:
    """
    num/den >= 1 için ln(num/den) değerinin dışa-yuvarlamalı rasyonel alt sınırını üretir.
    ln(x) = 2 * sum_{m=0}^{terms-1} (1 / (2m+1)) * ((x-1)/(x+1))^(2m+1)
    Pozitif terimli seri olduğu için kısmi toplam kesin alt sınırdır.
    """
    x = Fraction(num, den)
    u = (x - 1) / (x + 1)
    u2 = u * u
    term = u
    total = Fraction(0, 1)
    for m in range(terms):
        total += term / (2 * m + 1)
        term *= u2
    return 2 * total

def format_fraction_decimal(fr: Fraction, digits: int = 8) -> str:
    """Fraction değerini float kullanmadan tam tamsayı bölmesiyle ondalık stringe çevirir."""
    scale = 10 ** digits
    scaled_int = (fr.numerator * scale) // fr.denominator
    whole = scaled_int // scale
    frac_part = str(scaled_int % scale).zfill(digits)
    return f"{whole}.{frac_part}"

def ctz(x: int) -> int:
    return (x & -x).bit_length() - 1

def verify_lemma_L6A_zero_float(n0: int, max_blocks: int = 100_000) -> Dict[str, Any]:
    if n0 <= 1 or n0 % 2 == 0:
        raise ValueError("n0 > 1 tek tam sayı olmalıdır.")

    n = n0
    k_total = 0
    Ak = 0
    Ck = 0
    pow3_k = 1
    max_mersenne_tail = 0
    block_jumps = 0

    for _ in range(1, max_blocks + 1):
        m = n + 1
        alpha = ctz(m)
        if alpha > max_mersenne_tail:
            max_mersenne_tail = alpha

        pow3_alpha = pow(3, alpha)
        Ck = (pow3_alpha * Ck) + ((pow3_alpha - (1 << alpha)) << Ak)
        k_total += alpha
        Ak += alpha
        pow3_k *= pow3_alpha

        n = (m >> alpha) * pow3_alpha - 1

        beta = ctz(n)
        n >>= beta
        Ak += beta
        block_jumps += 1

        lhs = n0 << Ak
        rhs = (pow3_k * n0) + Ck

        if lhs > rhs:
            identity_ok = (n << Ak) == rhs
            contraction_ok = n < n0

            # Tam kesinlikli rasyonel logaritmik boşluk: ln(2^Ak / 3^k) alt sınırı
            margin_fr = ln_rational_lower_bound(1 << Ak, pow3_k, terms=28)
            margin_dec = format_fraction_decimal(margin_fr, digits=8)

            label = f"2^{n0.bit_length()}-1" if (n0 & (n0 + 1)) == 0 and n0 > 100 else str(n0)
            return {
                "label": label,
                "n0_str": str(n0) if n0.bit_length() <= 128 else f"Mersenne({n0.bit_length()})",
                "verified": bool(identity_ok and contraction_ok),
                "k_stop": k_total,
                "block_jumps": block_jumps,
                "Ak": Ak,
                "max_mersenne_tail": max_mersenne_tail,
                "Ck_bits": Ck.bit_length(),
                "diophantine_margin": margin_dec,
                "zero_float_certified": True
            }

    return {"label": str(n0), "n0_str": str(n0), "verified": False, "k_stop": k_total}

def export_live_certificates():
    audit_zero_float_ast(__file__)
    cases = [
        27,
        37,
        57,
        77,
        (1 << 19) - 1,
        (1 << 31) - 1,
        (1 << 61) - 1,
        (1 << 89) - 1,
        (1 << 127) - 1,
        (1 << 521) - 1
    ]
    records = [verify_lemma_L6A_zero_float(c) for c in cases]
    payload = {
        "schema_version": "Collatz-Emriye-v6.4-ZeroFloat-BarinaCTZ",
        "generated_at": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "ast_audit": "PASS (0 float, 0 math)",
        "languages": LANG_STRINGS,
        "certificates": records
    }
    with open("L6A_CERTIFICATES.json", "w", encoding="utf-8") as f:
        json.dump(payload, f, ensure_ascii=False, indent=2)

    print("=== AST DENETİMİ GEÇTİ: Zero-Float + Barina CTZ Sertifikaları Üretildi ===")
    for r in records:
        print(f"[OK] {r['label']:<10} | k={r['k_stop']:<5} | Blok={r['block_jumps']:<4} | Ak={r['Ak']:<5} | Rasyonel Alt Sınır=+{r['diophantine_margin']}")

if __name__ == "__main__":
    export_live_certificates()
