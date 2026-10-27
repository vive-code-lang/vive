#include <bit>
#include <cstdint>
#include "ieee.h"

extern "C" bool cpp_float(std::uint64_t payload, std::uint64_t *out) {
    *out = payload;
    return true;
}

extern "C" bool cpp_positive_direct(std::uint64_t payload, std::uint64_t *out) {
    *out = std::bit_cast<std::uint64_t>(static_cast<double>(payload));
    return true;
}

extern "C" bool cpp_negative_direct(std::uint64_t payload, std::uint64_t *out) {
    *out = std::bit_cast<std::uint64_t>(-static_cast<double>(std::uint64_t(0) - payload));
    return true;
}

extern "C" bool cpp_positive(std::uint64_t payload, std::uint64_t *out) {
    return vv_ieee_admitted() && cpp_positive_direct(payload, out);
}

extern "C" bool cpp_negative(std::uint64_t payload, std::uint64_t *out) {
    return vv_ieee_admitted() && cpp_negative_direct(payload, out);
}
