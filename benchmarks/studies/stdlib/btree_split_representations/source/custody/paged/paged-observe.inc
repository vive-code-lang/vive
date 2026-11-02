/* Inserted only in the observed specialization, after its generated record types. */
struct page_mark {
    const void *nodes, *entries, *links;
    uint64_t low, high, below, above;
};
static struct page_mark original[256];
static uint64_t original_count, split_query, expected_count, first_move, split_begin, split_end;
static unsigned active, reverting, forward, restored, inserted, whole_upper, whole_lower, old_boundary;
static uint64_t boundary_low, boundary_high;

static struct page_mark page_mark(const PAGE_RECORD *page) {
    const vv_slots *slots = &page->f1;
    const PAIR_RECORD *pairs = slots->data;
    struct page_mark mark = {page->f0.data, slots->data, page->f2.data, UINT64_MAX, 0, 0, 0};
    assert(mark.nodes && mark.entries && mark.links && slots->len && slots->len <= 64);
    for (size_t i = 0; i < slots->cap; ++i) {
        if (!vv_slots_has(slots,i)) continue;
        uint64_t key = pairs[i].f0.f0;
        if (key < mark.low) mark.low = key;
        if (key > mark.high) mark.high = key;
        if (key < split_query) ++mark.below; else ++mark.above;
    }
    assert(mark.below + mark.above == slots->len);
    return mark;
}
static bool same_backing(struct page_mark left, struct page_mark right) {
    return left.nodes == right.nodes && left.entries == right.entries && left.links == right.links;
}
static void begin_split(const vv_buffer *directory, uint64_t query) {
    assert(!active && directory->len <= sizeof original / sizeof *original);
    active = 1;
    split_begin = attempts;
    split_query = query;
    original_count = directory->len;
    const PAGE_RECORD *pages = directory->data;
    uint64_t total = 0;
    for (size_t i=0; i < directory->len; ++i) {
        original[i] = page_mark(&pages[i]);
        if (i) assert(original[i-1].high < original[i].low);
        total += original[i].below + original[i].above;
        if (original[i].below && original[i].above) {
            assert(!boundary_low && !boundary_high);
            boundary_low = original[i].below;
            boundary_high = original[i].above;
        }
    }
    assert(total == expected_count);
}
static void transferred(void) {
    if (first_move == UINT64_MAX) first_move = attempts;
}
static void note_descriptor(void) {
    assert(active);
    if (reverting) ++restored; else { ++forward; transferred(); }
}
static void note_insert(void) {
    if (active) { ++inserted; transferred(); }
}
static void end_split(const vv_buffer *low, const vv_buffer *high, bool ok) {
    assert(active);
    split_end = attempts;
    unsigned matched[256] = {0};
    uint64_t total = 0, new_pages = 0;
    for (unsigned side=0; side < (ok ? 2u : 1u); ++side) {
        const vv_buffer *directory = side ? high : low;
        const PAGE_RECORD *pages = directory->data;
        uint64_t previous_high=0;
        for (size_t j=0; j < directory->len; ++j) {
            struct page_mark now=page_mark(&pages[j]);
            total += now.below + now.above;
            if (j) assert(previous_high < now.low);
            previous_high = now.high;
            if (ok) assert(side ? !now.below : !now.above);
            size_t i=0;
            while (i < original_count && !same_backing(original[i],now)) ++i;
            if (i == original_count) { ++new_pages; continue; }
            assert(!matched[i]++);
            struct page_mark was = original[i];
            if (!ok || !was.below || !was.above) {
                assert(now.low == was.low && now.high == was.high &&
                       now.below == was.below && now.above == was.above);
                if (!ok) assert(i == j);
                else if (side) ++whole_upper; else ++whole_lower;
            } else {
                ++old_boundary;
                assert(side ? now.above == was.above : now.below == was.below);
            }
        }
    }
    for (size_t i=0;i < original_count;++i) assert(matched[i] == 1);
    assert(total == expected_count);
    if (ok) {
        unsigned interior = boundary_low && boundary_high;
        assert(new_pages == interior && old_boundary == interior && !restored);
        assert(inserted == (boundary_low < boundary_high ? boundary_low : boundary_high));
        assert(whole_upper == forward || (!forward && !whole_lower && !interior));
        if (whole_upper && first_move == UINT64_MAX) transferred();
    } else {
        assert(!new_pages && !inserted && forward == restored && original_count == low->len);
    }
    active = 0;
}
