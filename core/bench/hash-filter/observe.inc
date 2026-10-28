/* Follow each actual bucket link and free-list entry. Remember the addresses
   of resident descriptors and payloads before the checked scan takes ownership. */
static const void *storage, *metadata, *slots_by_id[64], *payload_by_id[64];
static uint64_t ids[64], present, expected_removed, expected_visited, removed_mask, visited_mask;
static unsigned original_count, expected_calls, calls, taken, open_count, before_attempt, end_attempt, before_events;
static unsigned max_chain, interior, head_only, tail_only;
static uint64_t mode, limit_count, observed_dirs;
static bool pending;

static bool chosen(uint64_t id) {
    return mode==1 || (mode==2 && !(id&1)) || (mode==3 && (id&3)==1) || (mode>=4 && id==mode-4);
}
static uint64_t inspect(const SET_RECORD *set, bool initial) {
    const vv_slots *cells=&set->f0;
    const uint64_t *meta=set->f1.data;
    const uint64_t dirs=set->f2+1,top=set->f3;
    bool used[256]={0};
    assert(top<=256 && cells->cap<=256 && set->f1.len==dirs+cells->cap);
    if(initial){storage=cells->data;metadata=meta;}
    else assert(cells->data==storage && meta==metadata);
    uint64_t mask=0;
    for(size_t bucket=0;bucket<dirs;++bucket) {
        size_t chain=0;
        for(uint64_t link=meta[bucket];link;link=meta[dirs+link-1]) {
            size_t slot=link-1;
            assert(slot<top && cells->used[slot] && !used[slot]);used[slot]=true;
            const vv_owner *value=(const vv_owner *)cells->data+slot;
            uint64_t id=value->data[0];
            assert(value->len==2 && id<64 && value->data[1]==(id^90) && !(mask&(UINT64_C(1)<<id)));
            mask|=UINT64_C(1)<<id;
            if(initial) {
                ids[original_count++]=id;
                slots_by_id[id]=value;payload_by_id[id]=value->data;
            } else assert(slots_by_id[id]==value && payload_by_id[id]==value->data);
            ++chain;
        }
        if(initial && chain>max_chain)max_chain=chain;
    }
    for(uint64_t link=set->f4;link;link=meta[dirs+link-1]) {
        size_t slot=link-1;assert(slot<top && !cells->used[slot] && !used[slot]);used[slot]=true;
    }
    for(size_t i=0;i<top;++i)assert(used[i]);
    assert((size_t)__builtin_popcountll(mask)==cells->len);
    return mask;
}
static void begin_scan(const SET_RECORD *set) {
    ++open_count;before_attempt=attempts;before_events=n_events;observed_dirs=set->f2+1;
    present=inspect(set,true);
    unsigned yielded=0;
    for(size_t i=0;i<original_count && yielded<limit_count;++i) {
        uint64_t id=ids[i],bit=UINT64_C(1)<<id;
        expected_visited|=bit;++expected_calls;
        if(chosen(id)){expected_removed|=bit;++yielded;}
    }
}
static void borrowed_item(const vv_owner *value) {
    assert(open_count==1 && !pending && calls<expected_calls);
    uint64_t id=ids[calls++];assert(slots_by_id[id]==value && value->data==payload_by_id[id]);
    visited_mask|=UINT64_C(1)<<id;pending=true;
}
static void took_item(const vv_owner *value) {
    assert(pending);uint64_t id=ids[calls-1];
    assert(chosen(id) && value->data==payload_by_id[id]);
    removed_mask|=UINT64_C(1)<<id;pending=false;++taken;
}
static void kept_item(void) { assert(pending && !chosen(ids[calls-1]));pending=false; }
static void unlink_position(const vv_owner *meta,uint64_t pred,uint64_t link_cell,uint64_t dirs) {
    if(!pending)return;
    if(pred<dirs)++head_only;
    else if(meta->data[link_cell])++interior;
    else ++tail_only;
}
static void end_scan(const SET_RECORD *set) {
    assert(!pending && calls==expected_calls && removed_mask==expected_removed && visited_mask==expected_visited);
    assert(inspect(set,false)==(present&~removed_mask));
    assert(n_events==before_events+taken && attempts==before_attempt);
    end_attempt=attempts;
}
