#include <cstddef>
#include <cstdint>
#include <span>

extern "C" void colang_affine(uint32_t *x, size_t n, uint32_t mul, uint32_t add) {
    for (auto &element : std::span{x, n})
        element = element * mul + add;
}

extern "C" void colang_axpy(uint32_t *__restrict y, const uint32_t *__restrict x,
                            size_t n, uint32_t a) {
    for (size_t i = 0; i < n; ++i)
        y[i] += a * x[i];
}
