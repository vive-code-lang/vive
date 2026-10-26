#include "../owned-collections/word_hash.h"
#include <unordered_map>
#include <unordered_set>

template<class K, class V> using LookupMap = std::unordered_map<K,V,OwnerHash>;
template<class K> using LookupSet = std::unordered_set<K,OwnerHash>;

#include "../borrowed_lookup/control_body.inc"
