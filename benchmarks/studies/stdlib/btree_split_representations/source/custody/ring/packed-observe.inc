/* This receiver is specialized to the actual move-only Scheduled benchmark.
   Retain every original nested payload address and each complete leaf buffer. */
struct page_mark { const void *storage; uint64_t low, high, below, above; };
static struct page_mark original[256];
static const void *key_payload[4096], *value_payload[4096];
static uint64_t original_count, split_query, expected_count, first_move, split_begin, split_end;
static unsigned active, reverting, forward, restored, inserted, whole_upper, whole_lower, old_boundary, initial_events;
static uint64_t boundary_low, boundary_high;

static struct page_mark mark(const PAGE_RECORD *page, bool before) {
    const vv_buffer *buf = &page->f0;
    const PAIR_RECORD *pair = buf->data;
    assert(buf->data && buf->len && buf->len <= 64);
    struct page_mark m = {buf->data, pair[0].f0.f0, pair[buf->len-1].f0.f0, 0, 0};
    for (size_t i=0; i<buf->len; ++i) {
        uint64_t key = pair[i].f0.f0;
        size_t rank = key / 2;
        assert((key & 1) && rank < expected_count && (!i || pair[i-1].f0.f0 < key));
        const uint64_t *kp=pair[i].f0.f1.data, *vp=pair[i].f1.f1.data;
        assert(kp && vp && kp != vp && *kp == key+1000000 && *vp == key+2000000);
        if (before) {
            assert(!key_payload[rank]);
            key_payload[rank]=kp;
            value_payload[rank]=vp;
        } else {
            assert(key_payload[rank]==kp && value_payload[rank]==vp);
        }
        if (key < split_query) ++m.below; else ++m.above;
    }
    return m;
}
static void begin_split(const vv_buffer *dir, uint64_t query) {
    assert(!active && expected_count <= 4096 && dir->len <= 256);
    active=1; split_begin=attempts; split_query=query; original_count=dir->len; initial_events=n_events;
    memset(key_payload,0,expected_count*sizeof *key_payload);
    const PAGE_RECORD *pages=dir->data;
    size_t total=0;
    for (size_t i=0;i<dir->len;++i) {
        original[i]=mark(&pages[i],true);
        if (i) assert(original[i-1].high<original[i].low);
        total+=original[i].below+original[i].above;
        if (original[i].below && original[i].above) {
            assert(!boundary_low && !boundary_high);
            boundary_low=original[i].below; boundary_high=original[i].above;
        }
    }
    assert(total==expected_count);
}
static void transferred(void) {
    if (first_move==UINT64_MAX) first_move=attempts;
}
static void note_page(void) { if (active) { ++forward; transferred(); } }
static void note_pair(void) { if (active) { ++inserted; transferred(); } }
static void end_split(const vv_buffer *low, const vv_buffer *high, bool ok) {
    assert(active && n_events==initial_events);
    split_end=attempts;
    unsigned matched[256]={0};
    size_t total=0, fresh=0;
    for (unsigned side=0;side<(ok?2u:1u);++side) {
        const vv_buffer *dir=side?high:low;
        const PAGE_RECORD *pages=dir->data;
        uint64_t previous=0;
        for (size_t j=0;j<dir->len;++j) {
            struct page_mark now=mark(&pages[j],false);
            if (j) assert(previous<now.low);
            previous=now.high;
            total+=now.below+now.above;
            if (ok) assert(side?!now.below:!now.above);
            size_t i=0;
            while (i<original_count && now.storage!=original[i].storage) ++i;
            if (i==original_count) { ++fresh; continue; }
            assert(!matched[i]++);
            struct page_mark was=original[i];
            if (!ok || !was.below || !was.above) {
                assert(now.low==was.low && now.high==was.high && now.below==was.below && now.above==was.above);
                if (!ok) assert(i==j); else if (side) ++whole_upper; else ++whole_lower;
            } else {
                ++old_boundary;
                assert(!side && now.low==was.low && now.below==was.below);
            }
        }
    }
    for (size_t i=0;i<original_count;++i) assert(matched[i]==1);
    assert(total==expected_count);
    if (ok) {
        unsigned interior=boundary_low && boundary_high;
        assert(fresh==interior && old_boundary==interior && inserted==boundary_high);
        assert(whole_upper+interior==forward || (!forward && !whole_lower && !interior));
        if (whole_upper && first_move==UINT64_MAX) transferred();
        if (first_move!=UINT64_MAX) assert(first_move==split_end);
    } else {
        assert(!fresh && !inserted && !forward && first_move==UINT64_MAX && low->len==original_count);
    }
    active=0;
}
