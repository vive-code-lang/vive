#include <stddef.h>
#include <stdint.h>

size_t colang_scan(const uint8_t *data, size_t length) {
  size_t pos = 0, count = 0;
  while (pos < length) {
    const size_t start = pos;
    const uint8_t b0 = data[pos++];
    if (b0 > length - pos) return ~start;
    pos += b0;
    ++count;
  }
  return count;
}
