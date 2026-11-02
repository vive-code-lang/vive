// The selected operation defines workload<Policy> for one complete table lifetime.
extern "C" bool run_map_word(lifecycle::Word n, lifecycle::Word mode, lifecycle::Word *out) {
    *out = workload<lifecycle::Map<lifecycle::Words>>(n, mode);
    return true;
}
extern "C" bool run_set_word(lifecycle::Word n, lifecycle::Word mode, lifecycle::Word *out) {
    *out = workload<lifecycle::Set<lifecycle::Words>>(n, mode);
    return true;
}
extern "C" bool run_map_owner(lifecycle::Word n, lifecycle::Word mode, lifecycle::Word *out) {
    *out = workload<lifecycle::Map<lifecycle::Owners>>(n, mode);
    return true;
}
extern "C" bool run_set_owner(lifecycle::Word n, lifecycle::Word mode, lifecycle::Word *out) {
    *out = workload<lifecycle::Set<lifecycle::Owners>>(n, mode);
    return true;
}
