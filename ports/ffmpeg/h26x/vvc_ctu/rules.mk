vvc_tree_rules := $(dir $(lastword $(MAKEFILE_LIST)))rules.c
vvc_ctu_symbols := coding_tree_unit decode_neighbour set_neighbour_available ctu_free_cus get_qPy ep_init_stat_coeff channel_range
vvc_ctu_private := $(foreach name,$(vvc_ctu_symbols),-Dff_vvc_$(name)=stock_ff_vvc_$(name))

vvc-ctu-rules: $(vvc_tree_rules) $(STOCK_SOURCE)/libavcodec/vvc/ctu.c $(FF_DEP_LIBS)
	$(CC) $(CPPFLAGS) $(CFLAGS) -I"$(STOCK_SOURCE)" -I"$(SRC_PATH)" -DVVC_STOCK_CTU='"$(STOCK_SOURCE)/libavcodec/vvc/ctu.c"' -DHAVE_AV_CONFIG_H $(vvc_ctu_private) -c "$<" -o vvc-ctu-rules.o
	$(call LINK,$(LDFLAGS) $(LDEXEFLAGS) $(LD_O) vvc-ctu-rules.o $(FF_EXTRALIBS))
