#include <map>
#include <set>

template<class K, class V> using LookupMap = std::map<K,V>;
template<class K> using LookupSet = std::set<K>;

#include "../borrowed_lookup/control_body.inc"
