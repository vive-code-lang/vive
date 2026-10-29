#include <cstdint>
#include <list>

extern "C" void list_start(), list_stop();

extern "C" __attribute__((noinline)) bool extract_work(std::list<uint64_t> &list, uint64_t mask,
                                                        uint64_t limit, uint64_t &sum) {
    uint64_t visited = 0, selected = 0;
    for (auto it = list.begin(); it != list.end() && selected < limit;) {
        uint64_t old = *it;
        *it += 256 + visited++;
        if ((mask >> (old & 7)) & 1) {
            sum = (sum * 33) ^ *it;
            it = list.erase(it);
            ++selected;
        } else {
            ++it;
        }
    }
    return true;
}

extern "C" bool vive_measure_extract(uint64_t n, uint64_t mask, uint64_t limit, uint64_t *digest) {
    std::list<uint64_t> list;
    for (uint64_t i = 0; i < n; ++i) list.push_back(i+1);
    *digest = 0;
    list_start();
    extract_work(list, mask, limit, *digest);
    list_stop();
    while (!list.empty()) {
        *digest = (*digest * 33) ^ list.front();
        list.pop_front();
    }
    return true;
}
