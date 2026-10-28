static const void *initial_storage, *boxed_storage, *payloads[4096];
static uint64_t input_n, input_spare;
static unsigned phases, before_attempt, box_attempt, back_attempt;

static void observe_slice(unsigned phase, const void *storage, size_t n) {
    assert(n==input_n && n<=4096 && phase<=3);
    const DUTY_RECORD *items=storage;
    if (phase==0) {
        assert(!phases);
        initial_storage=storage;
        before_attempt=attempts;
        for (size_t i=0;i<n;++i) payloads[i]=items[i].f0.data;
    } else {
        for (size_t i=0;i<n;++i) assert(items[i].f0.data==payloads[i]);
        assert(!n_events);
        if (phase==1) {
            assert(phases==1);
            boxed_storage=storage;
            box_attempt=attempts;
            assert(attempts==before_attempt+(n!=0 && input_spare!=0));
            if (n) assert((storage==initial_storage)==(input_spare==0));
        } else if (phase==2) {
            assert(phases==3 && attempts==box_attempt);
            if (n) assert(storage==boxed_storage);
            back_attempt=attempts;
        } else {
            assert(phases==1 && n && input_spare && attempts==before_attempt+1);
            assert(storage==initial_storage);
        }
    }
    phases |= 1u<<phase;
}
