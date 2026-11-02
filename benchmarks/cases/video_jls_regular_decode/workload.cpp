// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "mapping.hpp"
bench::Sample bench::exercise(void *symbol,const Settings &settings){return jls_mapping<false>(symbol,settings);}
