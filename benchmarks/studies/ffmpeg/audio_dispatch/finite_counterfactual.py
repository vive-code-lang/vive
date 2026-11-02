"""Print the Clang diagnostic variant of the c6014b6e7 registered FMA3 export."""
import argparse
from pathlib import Path

ZERO_ROW = '''
static inline __m256 vv_zero_fma(const uint8_t *left, const uint8_t *right, size_t groups) {
    __m256 acc = _mm256_setzero_ps();
    for (size_t i = 0; i < groups; ++i)
        acc = _mm256_fmadd_ps(vv_fma_load8(left + 32*i), vv_fma_load8(right + 32*i), acc);
    return acc;
}
'''
PACKED_REDUCTION = '''
static inline uint32_t vv_finite_f32_reduction(__m256 acc) {
    __m128 high = _mm256_extractf128_ps(acc, 1);
    __m128 paired = _mm_add_ps(_mm256_castps256_ps128(acc), high);
    __m128 summed = _mm_add_ps(paired, _mm_movehl_ps(high, paired));
    __m128 final = _mm_add_ps(summed, _mm_shuffle_ps(summed, summed, 1));
    return vv_ieee_bits32(_mm_cvtss_f32(final));
}
'''


def variant(source, mode, inline):
    name = 'static inline bool vv_p_3_finite('
    if mode != 'control':
        signature = name + 'const vv_bytes a0, const vv_bytes a1, uint64_t a2, uint64_t a3, uint64_t a4, uint64_t *restrict a5) {'
        head, body = source.split(signature)
        worker, tail = body.split('\n}\n#endif', 1)
        zero = 'vv_ieee_bits32((float)UINT64_C(0))'
        if worker.count(zero) != 8:
            raise ValueError('Expected the eight zero-initialized lanes of the registered FIR')
        worker = worker.replace(zero, 'UINT32_C(0)')
        start = worker.index('uint32_t vv_acc[8] =')
        end = worker.index('} L11_scalar:', start)
        window = 'vv_zero_fma(a0.data + s6, a1.data + s7, s8)'
        helper = ZERO_ROW
        if mode == 'packed':
            helper += PACKED_REDUCTION
            replacement = '(*a5) = vv_finite_f32_reduction(' + window + '); return true; '
        else:
            replacement = 'uint32_t vv_acc[8]; __m256 vv_sum = ' + window + '; memcpy(vv_acc, &vv_sum, sizeof vv_sum); '
            replacement += ''.join(f's{9+i} = vv_acc[{i}]; ' for i in range(8)) + 'goto L17; '
        head = head.replace('#include "finite_fma.h"', '#include "finite_fma.h"' + helper)
        source = head + signature + worker[:start] + replacement + worker[end:] + '\n}\n#endif' + tail
    if inline:
        source = source.replace(name, 'static inline __attribute__((always_inline)) bool vv_p_3_finite(')
    return source


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('emitted', type=Path, help='after/swr_fir_float.c from prepare.py')
    parser.add_argument('mode', choices=['control', 'zero', 'packed'])
    parser.add_argument('--allow-outline', action='store_true', help='let Clang choose the row call boundary')
    args = parser.parse_args()
    print(variant(args.emitted.read_text(), args.mode, not args.allow_outline), end='')
