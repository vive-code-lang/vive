extern "C" bool vive_mask(unsigned long long previous, unsigned long long id,
                          unsigned long long *result) {
    *result = id < 63 ? previous | (1ULL << id) : ~0ULL;
    return true;
}
