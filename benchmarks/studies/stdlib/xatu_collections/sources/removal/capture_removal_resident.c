static uintptr_t saved_key, saved_value;
static bool expected_hit;
static unsigned saved_attempts;
static void capture_resident(const vv_slots *cells, const vv_mutbytes *query, uint64_t start, uint64_t width) {
    expected_hit=false; saved_attempts=attempts;
    const vv_type_5 *buckets=cells->data;
    for(size_t j=0;j<cells->cap;++j){
        if(!cells->used[j])continue;
        const vv_type_4 *key=&buckets[j].f1;
        if(key->f1!=width)continue;
        size_t k=0;
        for(;k<width;++k){
            uint8_t got=key->f0.data[k/8]>>(56-8*(k%8));
            if(got!=query->data[start+k])break;
        }
        if(k!=width)continue;
        assert(!expected_hit); expected_hit=true;
        saved_key=(uintptr_t)key->f0.data; saved_value=(uintptr_t)buckets[j].f2.data;
    }
}
static void observed_hit(const vv_owner *resident, unsigned mode, size_t width) {
    assert(expected_hit && (uintptr_t)resident->data==saved_value);
    assert(attempts-saved_attempts==(mode>=2 && width!=0));
}
static void observed_miss(unsigned mode,size_t width) {
    assert(!expected_hit && attempts-saved_attempts==(mode>=2 && width!=0));
}
