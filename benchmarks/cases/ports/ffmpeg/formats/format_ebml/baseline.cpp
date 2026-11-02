#include <cstdint>
#include <cstring>
extern "C" bool cpp_format_ebml(std::uint64_t value, std::uint64_t *out) {
    const double number = static_cast<double>(value);
    std::memcpy(out, &number, sizeof(number));
    return true;
}
