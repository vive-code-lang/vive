#include "element.hpp"
#include <tuple>

using namespace queue_control;

struct Job { Word rank, id; FixedOwner data; };
static bool less(const Job &a, const Job &b) { return std::tie(a.rank, a.id) < std::tie(b.rank, b.id); }
static void observe(Word &h, const Job &job) {
    for (Word x : {job.rank, job.id, (*job.data)[0], (*job.data)[1]}) h = h * 33 + x;
}
static void sift_down(std::vector<Job> &heap) {
    std::size_t hole = 0;
    Job changed = std::move(heap.front());
    for (std::size_t child = 1; child < heap.size(); child = 2 * hole + 1) {
        if (child + 1 < heap.size() && less(heap[child], heap[child + 1])) ++child;
        if (!less(changed, heap[child])) break;
        heap[hole] = std::move(heap[child]); hole = child;
    }
    heap[hole] = std::move(changed);
}
extern "C" bool run_heap_edit(Word n, Word mode, Word *out) {
    std::vector<Job> heap; heap.reserve(n);
    for (Word id = 0; id < n; ++id) {
        heap.push_back({((13 * id) ^ 7) & 15, id, make<FixedOwner>(id)});
        std::push_heap(heap.begin(), heap.end(), less);
    }
    Word h = 7;
    for (Word i = 0; mode != 5 && i < n; ++i) {
        if (heap.empty()) { h = h * 33 + 225; break; }
        observe(h, heap.front());
        if (mode == 1 || (mode == 3 && !(i & 1))) {
            heap.front().rank = i & 3;
            sift_down(heap);
        } else if (mode == 2) heap.front().rank += 17 + i;
        else if (mode == 3 || mode == 4) { std::pop_heap(heap.begin(), heap.end(), less); heap.pop_back(); }
    }
    h = h * 33 + heap.size();
    while (!heap.empty()) { std::pop_heap(heap.begin(), heap.end(), less); observe(h, heap.back()); heap.pop_back(); }
    *out = h; return true;
}
