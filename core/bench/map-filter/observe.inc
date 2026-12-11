static unsigned nkeys, salt_value, predicate_mode, take_limit, change_mode;
static unsigned opened, closed, visits, key_borrows, extracted, interrupted, moves, crossing_moves, same_position, wrapped;
static unsigned before, after, key_attempt[64], value_attempt[64];
static uint64_t seen_mask, removed_mask, changed_mask;
static const void *key_data[64], *value_data[64], *backing;
static size_t old_position[64], pending_position, pending_id, previous_hole;
static bool pending, last_was_take;

#ifdef OWNED
typedef vv_owner Item;
static uint64_t tag(const Item *item) { assert(item->len==2 && item->data[1]==(item->data[0]^90)); return item->data[0]; }
static const void *payload(const Item *item) { return item->data; }
#else
typedef uint64_t Item;
static uint64_t tag(const Item *item) { return *item; }
static const void *payload(const Item *item) { (void)item; return NULL; }
#endif

static void filter_begin(unsigned n,unsigned salt,unsigned pred,unsigned limit,unsigned change) {
    assert(n<64);nkeys=n;salt_value=salt;predicate_mode=pred;take_limit=limit;change_mode=change;
    opened=closed=visits=key_borrows=extracted=interrupted=moves=crossing_moves=same_position=wrapped=0;
    before=after=0;seen_mask=removed_mask=changed_mask=0;pending=last_was_take=false;
}
static bool chosen(unsigned id) {
    return predicate_mode==1 || (predicate_mode==2 && !(id&1)) || (predicate_mode>=3 && id==predicate_mode-3);
}
static unsigned key_id(const Item *key) {
    uint64_t value=tag(key);
    assert((value&63)==salt_value && (value>>6)<nkeys);
    return (unsigned)(value>>6);
}
static uint64_t inspect(const vv_slots *slots,bool first) {
    assert(slots->data==backing);
    const Bucket *bank=slots->data;
    uint64_t mask=0;
    for(size_t pos=0;pos<slots->cap;++pos) if(slots->used[pos]) {
        const Bucket *b=&bank[pos];
        unsigned id=key_id(&b->f1);
        uint64_t bit=UINT64_C(1)<<id;
        assert(!(mask&bit));mask|=bit;
#ifdef OWNED
        size_t home=b->f0&(slots->cap-1);
#else
        size_t home=((__uint128_t)b->f0*slots->cap)>>64;
#endif
        if(first && home>pos) ++wrapped;
        for(size_t p=home;p!=pos;p=(p+1)&(slots->cap-1)) assert(slots->used[p]);
        if(first) {
            key_data[id]=payload(&b->f1);value_data[id]=payload(&b->f2);
#ifdef OWNED
            key_attempt[id]=live[index_of(b->f1.data)].attempt;
            value_attempt[id]=live[index_of(b->f2.data)].attempt;
#endif
        }
        assert(key_data[id]==payload(&b->f1) && value_data[id]==payload(&b->f2));
        assert(tag(&b->f2)==(id^((changed_mask&bit)?512:256)));
    }
    assert((size_t)__builtin_popcountll(mask)==slots->len);
    return mask;
}
static void filter_opened(const Map *map) {
    ++opened;before=attempts;backing=map->f0.data;
    assert(inspect(&map->f0,true)==((UINT64_C(1)<<nkeys)-1));
}
static void filter_next(const Visit *visit,const Item *value) {
    const Scan *scan=&visit->f0;const vv_slots *slots=&scan->f0;
    assert(!pending && opened==1 && slots->data==backing && !slots->used[scan->f2]);
    pending_position=scan->f2;pending_id=key_id(&visit->f2);
    uint64_t bit=UINT64_C(1)<<pending_id;
    assert(!(seen_mask&bit));seen_mask|=bit;++visits;
    assert(scan->f3==nkeys-visits && payload(&visit->f2)==key_data[pending_id]);
    assert(payload(value)==value_data[pending_id] && tag(value)==(pending_id^256));
    same_position+=last_was_take && previous_hole==pending_position;last_was_take=false;
    const Bucket *bank=slots->data;
    for(size_t i=0;i<slots->cap;++i) if(slots->used[i]) old_position[key_id(&bank[i].f1)]=i;
    pending=true;
}
static void filter_borrow(const Visit *visit,const Item *key) {
    assert(pending && key==&visit->f2 && key_id(key)==pending_id && payload(key)==key_data[pending_id]);
    ++key_borrows;
}
static void filter_kept(const Item *value,const Scan *scan) {
    assert(pending && scan->f0.used[pending_position] && scan->f3==nkeys-visits);
    const Bucket *resident=&((const Bucket *)scan->f0.data)[pending_position];
    assert(key_id(&resident->f1)==pending_id && payload(&resident->f1)==key_data[pending_id]);
    assert(tag(value)==tag(&resident->f2) && payload(value)==payload(&resident->f2));
    uint64_t bit=UINT64_C(1)<<pending_id;
    if(tag(value)==(pending_id^512)) {
        changed_mask|=bit;
#ifdef OWNED
        assert((payload(value)!=value_data[pending_id])==(change_mode==2));
#endif
        value_data[pending_id]=payload(value);
    } else {
        assert(tag(value)==(pending_id^256) && payload(value)==value_data[pending_id]);
        if(change_mode==2) ++interrupted;
        else assert(change_mode==0);
    }
    assert(interrupted || !chosen(pending_id));
    pending=false;
}
static void filter_took(const Scan *scan,const Item *key) {
    assert(pending && chosen(pending_id) && key_id(key)==pending_id && payload(key)==key_data[pending_id]);
    assert(scan->f2==pending_position && scan->f3==nkeys-visits);
    uint64_t bit=UINT64_C(1)<<pending_id;
    if(change_mode) changed_mask|=bit;
    removed_mask|=bit;++extracted;
    const vv_slots *slots=&scan->f0;const Bucket *bank=slots->data;
    for(size_t i=0;i<slots->cap;++i) if(slots->used[i]) {
        unsigned id=key_id(&bank[i].f1);
        if(old_position[id]!=i) { ++moves;crossing_moves+=old_position[id]<i; }
    }
    pending=false;last_was_take=true;previous_hole=pending_position;
}
static void filter_closed(const Map *map) {
    ++closed;after=attempts;
    assert(!pending && key_borrows==visits && interrupted<=1);
    assert(inspect(&map->f0,false)==(((UINT64_C(1)<<nkeys)-1)&~removed_mask));
    unsigned eligible=0;for(unsigned i=0;i<nkeys;++i) eligible+=chosen(i);
    if(!interrupted) {
        assert(extracted==(take_limit<eligible?take_limit:eligible));
        if(take_limit>eligible) assert(visits==nkeys);
    }
#ifdef OWNED
    assert(after-before==(change_mode==2?visits:0));
#else
    assert(after==before && !interrupted);
#endif
}
static void filter_print(void) {
    assert(opened==closed);
#ifdef OWNED
    if(opened) {
        unsigned replacements=change_mode==2?visits-interrupted:0;
        assert(n_events==2*nkeys+replacements);
        for(unsigned id=0;id<nkeys;++id) {
            unsigned key_events=0,value_events=0;
            for(unsigned i=0;i<n_events;++i) {
                if(events[i].attempt==key_attempt[id]) { assert(events[i].head==(((uint64_t)id<<6)|salt_value));++key_events; }
                if(events[i].attempt==value_attempt[id]) {
                    uint64_t bit=UINT64_C(1)<<id;
                    assert(events[i].head==(id^((change_mode==1 && (changed_mask&bit))?512:256)));++value_events;
                }
            }
            assert(key_events==1 && value_events==1);
        }
    }
#endif
    printf("%u %u %u %u %u %u %u %u %u %u %u %u %"PRIu64" %"PRIu64" %"PRIu64"|",
           opened,before,after,visits,key_borrows,extracted,interrupted,moves,crossing_moves,same_position,wrapped,nkeys,
           seen_mask,removed_mask,changed_mask);
}
