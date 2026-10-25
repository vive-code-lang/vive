extern "C" void resource_finish(unsigned);
extern "C" void resource_dispose(unsigned, unsigned);
extern "C" void resource_abort(unsigned, unsigned);
extern "C" unsigned resource_work(unsigned);

template<bool MustFinish>
struct Owner {
    unsigned fd;
    unsigned reason = 2;
    bool live = true;

    void finish() {
        resource_finish(fd);
        live = false;
    }

    ~Owner() {
        if (live) {
            if constexpr (MustFinish) {
                resource_abort(fd, reason);
            } else {
                resource_dispose(fd, reason);
            }
        }
    }
};

template<bool KeepLeft, bool KeepRight, bool MustFinish>
unsigned run(unsigned fd, const unsigned char *choices, unsigned result) {
    Owner<MustFinish> owner{fd};
    if (choices[0] == 2 || choices[1] == 2) return 2;
    if (!(choices[0] == 1 ? KeepRight : KeepLeft)) owner.finish();
    unsigned out = resource_work(result);
    owner.reason = out;
    return out;
}

extern "C" unsigned cleanup_mixed(unsigned fd, const unsigned char *c, unsigned r) {
    return run<true, false, false>(fd, c, r);
}
extern "C" unsigned cleanup_live(unsigned fd, const unsigned char *c, unsigned r) {
    return run<true, true, false>(fd, c, r);
}
extern "C" unsigned cleanup_dead(unsigned fd, const unsigned char *c, unsigned r) {
    return run<false, false, true>(fd, c, r);
}
