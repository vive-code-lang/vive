#include "scanner.cpp"

extern "C" bool cpp_scan_frames(const std::uint8_t *data, std::size_t size, std::uint64_t *out) {
    *out = vive_scan(data, size);
    return true;
}
