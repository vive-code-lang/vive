// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "replay.hpp"
bench::Sample bench::exercise(void *symbol,const Settings &settings){return cabac_replay::exercise<false>(symbol,settings);}
