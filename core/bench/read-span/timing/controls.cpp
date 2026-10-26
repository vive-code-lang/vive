#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <span>

extern "C" bool host_control(const uint64_t *ptr, size_t n, uint64_t key, uint64_t *out) {
    std::span<const uint64_t> words(ptr, n);
#if TASK == 0
    if (n < 5) return false;
    *out = words[0] && words[4] >= words[1] ? 0 : (words[3] + 1 <= words[2] ? 1 : 2);
#elif TASK == 1
    if (n < 4) return false;
    if (!words[0]) *out = !words[2];
    else if (words[1] == 1) *out = 3;
    else if (words[1] != 0) return false;
    else *out = words[3] ? 2 : 3;
#elif TASK == 3
    *out = std::upper_bound(words.begin(), words.end(), key) - words.begin();
#else
    auto it = std::lower_bound(words.begin(), words.end(), key);
#if TASK == 4
    if (it == words.end() || *it != key) return false;
#endif
    *out = it - words.begin();
#endif
    return true;
}
