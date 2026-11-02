/* Inspect the two directory levels without changing any subject storage. */
struct group_mark { const void *backing; uint64_t lo, hi, leaves; };
static struct group_mark groups_before[256];
static PAGE_RECORD left_flat[256], right_flat[256];
static unsigned groups_count, groups_low, groups_high, groups_forward, leaves_explicit, leaves_implicit;

static struct group_mark group_mark(const GROUP_RECORD *g) {
    const PAGE_RECORD *pages=g->f0.data;
    assert(g->f0.len && g->f0.len<=32);
    const vv_buffer *l=&pages[0].f0,*r=&pages[g->f0.len-1].f0;
    const PAIR_RECORD *low=l->data,*high=r->data;
    assert(l->len && r->len);
    return (struct group_mark){g->f0.data,low[0].f0.f0,high[r->len-1].f0.f0,g->f0.len};
}
static vv_buffer flatten_groups(const vv_buffer *dir,PAGE_RECORD *flat) {
    const GROUP_RECORD *groups=dir->data;
    size_t count=0;
    for(size_t i=0;i<dir->len;++i) {
        const vv_buffer *p=&groups[i].f0;
        assert(count+p->len<=256);
        memcpy(flat+count,p->data,p->len*sizeof *flat);
        count+=p->len;
    }
    return (vv_buffer){flat,count,count};
}
static void tier_begin(const vv_buffer *dir,uint64_t query) {
    assert(dir->len<=256);
    groups_count=dir->len;groups_low=groups_high=groups_forward=leaves_explicit=leaves_implicit=0;
    for(size_t i=0;i<dir->len;++i) {
        groups_before[i]=group_mark(&((const GROUP_RECORD *)dir->data)[i]);
        if(i)assert(groups_before[i-1].hi<groups_before[i].lo);
    }
    vv_buffer b=flatten_groups(dir,left_flat);begin_split(&b,query);
}
static void tier_note_page(void) {
    if(active){++leaves_explicit;note_page();}
}
static void tier_note_group(size_t leaves) {
    if(active){++groups_forward;leaves_implicit+=leaves;forward+=leaves;transferred();}
}
static void tier_end(const vv_buffer *low,const vv_buffer *high,bool ok) {
    unsigned matched[256]={0};size_t fresh=0,interior=0;
    for(size_t i=0;i<groups_count;++i)
        interior+=(groups_before[i].lo<split_query && groups_before[i].hi>=split_query);
    assert(interior<=1);
    for(unsigned side=0;side<(ok?2u:1u);++side) {
        const vv_buffer *dir=side?high:low;
        uint64_t previous=0;
        for(size_t j=0;j<dir->len;++j) {
            struct group_mark now=group_mark(&((const GROUP_RECORD *)dir->data)[j]);
            if(j)assert(previous<now.lo);previous=now.hi;
            if(ok)assert(side?now.lo>=split_query:now.hi<split_query);
            size_t i=0;while(i<groups_count && groups_before[i].backing!=now.backing)++i;
            if(i==groups_count){++fresh;continue;}
            assert(!matched[i]++);
            struct group_mark old=groups_before[i];
            if(!ok || old.lo>=split_query || old.hi<split_query) {
                assert(old.lo==now.lo && old.hi==now.hi && old.leaves==now.leaves);
                if(!ok)assert(j==i);else if(side)++groups_high;else ++groups_low;
            } else assert(!side && old.lo==now.lo);
        }
    }
    for(size_t i=0;i<groups_count;++i)assert(matched[i]==1);
    if(ok){assert(fresh==interior && (groups_high==groups_forward || (!groups_low && !interior && !groups_forward)));}
    else assert(!fresh && !groups_forward && !leaves_explicit && !leaves_implicit);
    vv_buffer l=flatten_groups(low,left_flat),h={0};if(ok)h=flatten_groups(high,right_flat);
    end_split(&l,ok?&h:NULL,ok);
}
