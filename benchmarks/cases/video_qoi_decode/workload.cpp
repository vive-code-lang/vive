#include "qoi_workload.hpp"
bench::Sample bench::exercise(void*p,const Settings&s){return qoi_exercise<false>(p,s);}
