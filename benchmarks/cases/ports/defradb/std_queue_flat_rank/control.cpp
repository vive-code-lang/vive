#include <algorithm>
#include <cstdint>

using word = std::uint64_t;
static constexpr word sign = word{1} << 63;

struct Ranked {
    word key, id;
    bool operator<(const Ranked &other) const {
        return key < other.key || (key == other.key && id < other.id);
    }
};

// This C-layout owner lives inside Rust. Only the ranked array allocates.
struct Queue { Ranked *rows; word size, capacity; };

extern "C" void topk_init(Queue *q, word k) noexcept {
    *q = {k ? new Ranked[k] : nullptr, 0, k};
}
extern "C" void topk_drop(Queue *q) noexcept { delete[] q->rows; }

extern "C" void topk_offer(Queue *q, word bits, word id) noexcept {
    Ranked item{bits & sign ? ~bits : bits ^ sign, id};
    if (q->size == q->capacity) {
        if (!q->size || q->rows[0] < item) return;
        std::pop_heap(q->rows, q->rows + q->size);
        q->rows[q->size - 1] = item;
    } else {
        q->rows[q->size++] = item;
    }
    std::push_heap(q->rows, q->rows + q->size);
}

extern "C" bool topk_pop(Queue *q, word *bits, word *id) noexcept {
    if (!q->size) return false;
    std::pop_heap(q->rows, q->rows + q->size);
    const auto [key, node] = q->rows[--q->size];
    *bits = key & sign ? key ^ sign : ~key;
    *id = node;
    return true;
}
