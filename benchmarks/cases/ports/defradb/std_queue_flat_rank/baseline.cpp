#include "control.cpp"
#include <vector>

static word read(const std::uint8_t *p) {
    word value = 0;
    for (unsigned i = 0; i < 8; ++i) value |= word(p[i]) << (8 * i);
    return value;
}
static void write(std::uint8_t *p, word value) {
    for (unsigned i = 0; i < 8; ++i) p[i] = value >> (8 * i);
}

extern "C" bool cpp_flat_rank(const std::uint8_t *input, std::size_t size, std::uint8_t *out,
                              std::size_t out_size, word limit, word composed, word *retained) {
    Queue queue{};
    if (!composed) topk_init(&queue, limit);
    std::vector<Ranked> stock;
    if (composed) stock.reserve(limit + 1);
    for (std::size_t at = 0; at < size; at += 16) {
        word id = read(input + at), bits = read(input + at + 8);
        if (!composed) topk_offer(&queue, bits, id);
        else {
            stock.push_back({bits & sign ? ~bits : bits ^ sign, id});
            std::push_heap(stock.begin(), stock.end());
            if (stock.size() > limit) { std::pop_heap(stock.begin(), stock.end()); stock.pop_back(); }
        }
    }
    *retained = composed ? stock.size() : queue.size;
    if (out_size < *retained * 16) { topk_drop(&queue); return false; }
    for (word i = *retained; i-- > 0;) {
        word bits, id;
        if (composed) {
            std::pop_heap(stock.begin(), stock.end());
            auto v = stock.back(); stock.pop_back();
            bits = v.key & sign ? v.key ^ sign : ~v.key; id = v.id;
        } else topk_pop(&queue, &bits, &id);
        write(out + 16 * i, id); write(out + 16 * i + 8, bits);
    }
    topk_drop(&queue); return true;
}
