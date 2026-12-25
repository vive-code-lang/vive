"""Declared fragment effects and execution of supplied blocks and operands."""
import unittest

from surface.tests.native import Diagnostic, request


def definition(source, name):
    return request("api", path="test.vive", source=source)["templates"][name]


def result(source):
    return request("run", path="test.vive", source=source, entry="probe")["observation"]["result"]


class TemplateEffects(unittest.TestCase):
    def test_tuple_lender_tracks_the_column_that_supplied_the_formal(self):
        source = """record Job value:word derive copy forget
fragment Bind(place dst,syntax pairs)
  static for (left,right) in pairs
    worker := fn({left}:&Job) -> cell:&word@LENDER
      return &READ.value
    next := Job(7)
    q := worker(&next)
    let v:word
    ref.word(v,q)
    drop(q)
    dst = v
pub fn probe() -> answer:word
  held := Job(11)
  other := Job(13)
  expand Bind(answer,[(held,SECOND)])
"""
        for second, captured in (("held", 11), ("other", 13)):
            for lender, expected in (("left", 7), ("right", captured)):
                with self.subTest(second=second, lender=lender):
                    program = source.replace("SECOND", second).replace("LENDER", lender)
                    self.assertEqual(result(program.replace("READ", lender)), expected)
                    wrong = "right" if lender == "left" else "left"
                    with self.assertRaisesRegex(Diagnostic, "must derive"):
                        result(program.replace("READ", wrong))

    def test_fragment_import_cannot_fall_back_to_a_private_receiver(self):
        buyer = """import provider (Pick)
pub fn probe():word
  expand Pick()
"""
        provider = """import seller as q
record Product cost:word derive copy forget
fn Product_price(p:Product):word => p.cost
pub fragment Pick()
  q := Product(11)
  return q.price()
"""
        files = {"provider.vive": provider, "seller.vive": "pub fn item():word => 17"}
        case = dict(source=buyer, path="buyer.vive", files=files, entry="probe")
        with self.assertRaisesRegex(Diagnostic, r"unknown procedure 'q\.price'"):
            request("run", **case)
        files["seller.vive"] += "\npub fn price():word => 13"
        self.assertEqual(request("run", **case)["observation"]["result"], 13)
        files["provider.vive"] = provider.replace("import seller as q\n", "")
        case["source"] = "import seller as q\n" + buyer
        self.assertEqual(request("run", **case)["observation"]["result"], 11)

    def test_fragment_import_cannot_fall_back_to_a_byte_write(self):
        source = """import provider (Put)
pub fn probe(edit data:mutbytes):word
  expand Put(data)
"""
        provider = """import seller as q
pub fragment Put(place q)
  return q.write(1, "hi")
"""
        files = {"provider.vive": provider, "seller.vive": "pub fn item():word => 17"}
        case = dict(source=source, path="buyer.vive", files=files, entry="probe", inputs=["hex:616263"])
        with self.assertRaisesRegex(Diagnostic, r"unknown procedure 'q\.write'"):
            request("run", **case)
        files["seller.vive"] += "\npub fn write(at:word, src:bytes):word => at +% 90"
        self.assertEqual(request("run", **case)["observation"],
                         dict(status="ok", result=91, mutableBytes=[[97, 98, 99]]))

    def test_selected_worker_contributes_only_its_component_of_a_name(self):
        buyer = """import provider (Build)
fn x_fee():word => 29
fn outer_fee():word => 19
fn outer_outer():word => 13
instantiate Build(probe,outer)
"""
        provider = """signature Measure(x:word)
signature Other(y:word)
fn x_fee():word => 7
fn fee_x():word => 3
fn fee_outer():word => 5
fn x_x():word => 11
fragment Pick(syntax x)
  return {x}_fee() +% fee_{x}() +% {x}_{x}()
pub family Build(name,x)
  pub fn name():word
    total := 0
    static for S in [Measure,Other]
      apply := fn(..S):word
        expand Pick(x)
      total = total *% 100 +% apply(5)
    return total
"""
        for call in ("Pick(x)", "Pick(..)"):
            with self.subTest(call=call):
                issued = provider.replace("expand Pick(x)", "expand " + call)
                case = dict(path="buyer.vive", source=buyer, entry="probe")
                answer = request("run", **case, files={"provider.vive": issued})
                self.assertEqual(answer["observation"]["result"], 2137)
                missing = issued.replace("fn x_fee():word => 7\n", "")
                with self.assertRaisesRegex(Diagnostic, "x_fee.*defining scope"):
                    request("run", **case, files={"provider.vive": missing})

    def test_selected_formal_replaces_the_entire_supplied_call(self):
        source = """signature Measure(x:word)
fn read_fee():word => 41
fragment Run(syntax x)
  f := fn(..Measure):word
    return x
  return f(5)
fragment Wrap(syntax k)
  expand Run(read_{k}())
pub fn probe():word
  expand Wrap(fee)
"""
        self.assertEqual(result(source), 5)
        self.assertEqual(result(source.replace("read_{k}()", "read_fee()")), 5)
        private = source.replace("  expand Run(read_{k}())",
                                 "  cell_{k} := 41\n  expand Run(cell_{k})")
        self.assertEqual(result(private), 5)

    def test_selected_formal_keeps_the_other_static_component(self):
        source = """signature Measure(x:word)
fn fee_x():word => 7
fn x_fee():word => 3
fn K_x():word => 41
fn x_K():word => 43
fragment Pick(syntax x,syntax part)
  return {part}_{x}() *% 10 +% {x}_{part}()
family Build(name,x)
  pub fn name():word
    total := 0
    static for (S,K) in [(Measure,fee)]
      apply := fn(..S):word
        expand Pick(x,K)
      total = total +% apply(5)
    return total
instantiate Build(probe,outer)
"""
        self.assertEqual(result(source), 73)
        nested = source.replace("fn fee_x()", "fn late_x():word => 2\nfn x_late():word => 9\nfn fee_x()")
        nested = nested.replace("        expand Pick(x,K)",
                                "        static expand K in [late]\n          expand Pick(x,K)")
        self.assertEqual(result(nested), 29)
        capture = source.replace("total := 0", "x_fee := 41\n    total := 0")
        capture = capture.replace("{part}_{x}() *% 10 +% {x}_{part}()", "{x}_fee")
        with self.assertRaisesRegex(Diagnostic, "fragment needs an input for 'x_fee'"):
            result(capture)

    def test_inner_lender_uses_the_same_cell_as_the_body(self):
        source = """record Job value:word derive copy forget
fragment Bind(syntax pairs)
  static for (left,right) in pairs
    worker := fn({left}:&Job, spare:&Job) -> cell:&word@LENDER
      return &READ.value
    next := Job(7)
    another := Job(23)
    q := worker(&another,&next)
    let v:word
    ref.word(v,q)
    drop(q)
    return v
fragment Wrap()
  outer := fn(held:&Job):word
    expand Bind([(held,held)])
  job := Job(11)
  return outer(&job)
pub fn probe():word
  expand Wrap()
"""
        for lender, read, expected in (("left", "left", 23), ("right", "right", 11),
                                       ("left|spare", "spare", 7)):
            with self.subTest(lender=lender):
                self.assertEqual(result(source.replace("LENDER", lender).replace("READ", read)), expected)
        shared = source.replace("q := worker(&another,&next)", "q := worker(right,&next)")
        self.assertEqual(result(shared.replace("LENDER", "right").replace("READ", "right")), 11)
        for lender, read in (("left", "right"), ("right", "left")):
            with self.assertRaisesRegex(Diagnostic, "must derive"):
                result(source.replace("LENDER", lender).replace("READ", read))
        with self.assertRaisesRegex(Diagnostic, "unknown borrow source"):
            result(source.replace("LENDER", "absent|spare").replace("READ", "spare"))

    def test_captured_slice_and_repeated_arguments_share_storage(self):
        source = """fn trial(src:slice<word>):word
  sum := fn(a b:slice<word>):word
    return src[0] +% a[1] +% b[2]
  return sum(src,src)
pub fn probe():word
  data:word[3] := ..0
  data[0] = 3
  data[1] = 5
  data[2] = 11
  return trial(data[0,3])
"""
        self.assertEqual(result(source), 19)

    def test_captured_edit_cannot_also_be_an_explicit_edit(self):
        source = """record Job value:word derive copy forget
pub fn probe():word
  obj := Job(5)
  set := fn(edit a:Job):word
    obj.value = 7
    a.value = 11
    return obj.value
  return set(edit obj)
"""
        with self.assertRaisesRegex(Diagnostic, "duplicate slot in call"):
            result(source)

    def test_match_rows_include_the_supplied_arm_before_filling_defaults(self):
        source = """pub fragment Choose(n:word)
  return match n
    1 => 7
    2 =>
      ..body
    _ => 7, 12, 3
pub fn probe() -> x:word y:word=8 z:word=9
  expand Choose(%s)
    yield 3, 4
"""
        self.assertEqual([result(source % i) for i in (1, 2, 3)], [[7, 8, 9], [3, 4, 9], [7, 12, 3]])

    def test_each_visit_to_a_supplied_block_keeps_the_hosting_loop(self):
        source = """fragment Stop()
  break
pub fragment Choose(place out)
  repeat 3
    out +%= 1
    repeat 2
      out +%= 0
      ..body
pub fn probe():word
  count := 0
  expand Choose(count)
    static for i in [1 2]
      expand Stop()
  return count
"""
        for code, expected in ((source, 3), (source.replace("      ..body", "    ..body"), 1)):
            self.assertIn({"body": ["loop"]}, definition(code, "Choose")["effects"])
            self.assertEqual(result(code), expected)
            self.assertEqual(result(code.replace("expand Stop()", "break")), expected)

    def test_a_private_helper_can_exit_the_worker_or_its_caller(self):
        head = "fragment Leaf()\n  return 9\npub fragment Call(n:word)\n  inner := fn(num:word):word\n"
        tail = "  return inner(n) +% 3\npub fn probe():word\n  expand Call(1)\n"
        self.assertEqual(result(head + "    expand Leaf()\n    return num\n" + tail), 12)
        self.assertEqual(result(head + "    return num\n  expand Leaf()\n" + tail), 9)

    def test_a_refused_instruction_retries_the_selected_block(self):
        source = """pub fragment Try(place calls, place tries)
  retry
    calls +%= 1
    retry
      tries +%= 1
      ..body
pub fn probe():word
  calls := 0
  tries := 0
  result := 0
  expand Try(calls,tries)
    divisor := tries -% 1
    int.div result tries divisor or retry
  return calls
"""
        self.assertIn({"body": ["retry"]}, definition(source, "Try")["effects"])
        self.assertEqual(result(source), 1)
        self.assertEqual(result(source.replace("      ..body", "    ..body")), 2)

    def test_a_supplied_block_reaches_the_selected_match_or_handler(self):
        head = """pub fragment Route(place out)
  out = match 1
    _ =>
      on fail return 1
      inner := match 1
        0 => 0
        _ =>
          on fail return 2
          on fail return 3
"""
        tail = """pub fn probe():word
  count := 0
  expand Route(count)
    %s
  return count
"""
        inner = "          ..body\n      yield inner +% 1\n"
        outer = "          yield 0\n      ..body\n"
        for action, nested, top in (("yield 5", 6, 5), ("yield fail", 3, 1), ("guard 0 == 1\n    yield 0", 3, 1)):
            self.assertEqual(result(head + inner + tail % action), nested)
            self.assertEqual(result(head + outer + tail % action), top)

    def test_a_private_label_keeps_the_selected_public_input(self):
        source = """fragment Relay(syntax dest)
  goto dest
pub fragment Choose(syntax first,syntax second)
  expand Relay(%s)
fragment Call()
  expand Choose(good,bad)
  good:
  return 1
  bad:
  return 2
pub fn probe():word
  expand Call()
"""
        for role, value in (("first", 1), ("second", 2)):
            code = source % role
            self.assertEqual(result(code), value)
            self.assertEqual(result(code.replace("good", "chosen")), value)

    def test_core_branches_bind_the_callers_labels_in_order(self):
        source = """pub variant Flag = Hit | Miss derive copy forget
pub fragment Edge(syntax v,syntax tag,syntax first,syntax second)
  %s -> %s
pub fn probe():word = core(out)
  locals f:Flag
  inject f Hit
  expand Edge(f,Hit,left,right)
left: set out 3
  return ok
right: set out 5
  return ok
end
"""
        for targets, value in (("first second", 3), ("second first", 5)):
            for test in ("eq 1 1", "case v {tag}"):
                code = source % (test, targets)
                self.assertEqual(result(code), value)
                self.assertEqual([s["label"] for s in definition(code, "Edge")["effects"]], targets.split())
        with self.assertRaisesRegex(Diagnostic, "pass the caller label 'left'"):
            result(source % ("eq 1 1", "left second"))
        partial = (source % ("eq 1 1", "{first}t second")).replace(",left,right", ",lef,right")
        with self.assertRaisesRegex(Diagnostic, "pass the caller label 'left'"):
            result(partial)

    def test_the_caller_assembles_a_label_before_passing_it(self):
        source = """fragment Jump(syntax label)
  goto label
fragment Relay(syntax p)
  expand Jump(p)
pub fn probe():word
  static for name in [ready]
    expand Relay({name}_next)
  return 0
  ready_next:
  return 7
"""
        self.assertEqual(result(source), 7)
        partial = source.replace("Jump(p)", "Jump({p}_next)").replace("Relay({name}_next)", "Relay(name)")
        with self.assertRaisesRegex(Diagnostic, "pass the caller label 'ready_next'"):
            result(partial)

    def test_an_inline_exit_after_a_selected_condition(self):
        code = """pub fragment Edge(syntax ready)
  if {ready} return 3
pub fn probe():word
  expand Edge(true)
  return 5
"""
        self.assertEqual(result(code), 3)
        self.assertIn({"exit": "return"}, definition(code, "Edge")["effects"])

    def test_a_core_return_cannot_take_its_arm_from_an_input(self):
        code = """pub fragment Exit(syntax arm)
  return arm
pub proc probe in out?:word ok out err out
  set out 7
  expand Exit(err)
end
"""
        with self.assertRaisesRegex(Diagnostic, "write 'err' directly"):
            result(code)
        self.assertEqual(result(code.replace("return arm", "return ok")), 7)

    def test_core_variant_returns_preserve_the_constructor(self):
        source = """pub variant Answer = Yes n:word | No n:word derive copy forget
pub fragment Reply(syntax dst,syntax payload)
  return {dst} %s {payload}
pub fn probe():Answer = core(out)
  locals n:word
  set n 3
  expand Reply(out,n)
end
"""
        for tag in ("Yes", "No"):
            self.assertEqual(result(source % tag), {"tag": tag, "payload": [3]})

    def test_an_issued_worker_keeps_its_selected_jump_and_variant(self):
        source = """pub variant Flag = Yes | No derive copy forget
fragment Exit(syntax dst,syntax tag)
  return dst tag
pub family Pick(name,arm,edge)
  pub fn name():Flag = core(out)
    jump edge
  good:
    return out arm
  bad: return out No
  end
instantiate Pick(probe,%s,%s)
"""
        for arm, edge, tag in (("Yes", "good", "Yes"), ("No", "good", "No"), ("Yes", "bad", "No")):
            program = source % (arm, edge)
            self.assertEqual(result(program)["tag"], tag)
            self.assertEqual(result(program.replace("return out arm", "expand Exit(out,arm)"))["tag"], tag)

    def test_variant_names_are_inputs_and_call_outcomes_are_keywords(self):
        code = """pub variant Answer = ok | err derive copy forget
fn step()
  return
pub fragment Pick(place value,syntax first,syntax second)
  match %s
    first => return 3
    second => return 13
pub fn probe():word
  a := Answer.ok()
  expand Pick(a,ok,err)
"""
        self.assertEqual(result(code % "value"), 3)
        self.assertEqual(result(code.replace("a,ok,err", "a,err,ok") % "value"), 13)
        with self.assertRaisesRegex(Diagnostic, "write 'ok' directly"):
            result(code % "try step()")

    def test_case_extraction_and_opening_retain_the_tag_and_miss(self):
        source = """pub variant Box = Yes n:word | No n:word derive copy forget
pub fragment Pick(place box,syntax arm,syntax miss) local n
  %s
pub fn probe():word
  x := Box.Yes(3)
  expand Pick(x,%s,missed)
  missed:
  return 13
"""
        for body in ("case(box,arm,n) else miss\n  return n",
                     "on fail goto miss\n  with edit box as arm(n)?\n    return n"):
            for tag, expected in (("Yes", 3), ("No", 13)):
                code = source % (body, tag)
                self.assertEqual(result(code), expected)
                self.assertIn({"label": "miss", "use": "goto"}, definition(code, "Pick")["effects"])

    def test_a_relay_supplies_workers_from_its_own_table(self):
        files = {
            "maker.vive": """fn step():word => 3
pub fragment Use(place dst,syntax jobs)
  static for action in jobs
    dst = action()
""",
            "relay.vive": """import maker (Use)
fn step():word => 5
pub static table Jobs
  step
pub fragment Relay(place dst,syntax tasks)
  expand Use(dst,tasks)
pub fragment RelayJobs(place dst)
  expand Relay(dst,Jobs)
"""}
        source = """import relay (Relay,RelayJobs,Jobs)
fn step():word => 7
pub fn probe():word
  out := 0
  expand %s
  return out
"""
        for supplied, expected in (("RelayJobs(out)", 5), ("Relay(out,Jobs)", 3), ("Relay(out,[step])", 7)):
            call = dict(path="app.vive", files=files, source=source % supplied, entry="probe")
            self.assertEqual(request("run", **call)["observation"]["result"], expected)

    def test_match_as_binds_catalog_members_to_their_inputs(self):
        source = """pub codes Color
  Red Blue
pub fragment Pick(place n,syntax first,syntax second)
  return match n as Color
    first => 3
    second => 13
    _ => 8
pub fn probe():word
  n := 0
  expand Pick(n,%s,%s)
"""
        for a, b, expected in (("Red", "Blue", 3), ("Blue", "Red", 13)):
            self.assertEqual(result(source % (a, b)), expected)

    def test_a_generated_worker_keeps_the_origin_of_a_record_opening(self):
        mixed = """pub family Pick(name,T)
  static for labels in [T%s]
    pub fn name() -> out:word
      static for task in labels
        out = {task}()
"""
        default = """pub family Pick(name,T,rows=T(..),labels=rows)
  static for task in labels
    pub fn name():word => {task}()
"""
        app = """import seller (Pick)
record Shape step:word derive copy forget
fn step():word => 7
instantiate Pick(probe,Shape%s)
"""
        for template, caller, expected in ((mixed % "(..)", "", 3), (mixed % "", "(..)", 7),
                                           (default, "", 3), (default, ",Shape(..)", 7)):
            seller = "fn step():word => 3\n" + template
            observed = request("run", path="app.vive", source=app % caller,
                               files={"seller.vive": seller}, entry="probe")
            self.assertEqual(observed["observation"]["result"], expected)

    def test_supplied_collection_name_keeps_its_quotes(self):
        for data, selector in [
            ("static table `Fees-1`\n  fee", "amounts"),
            ("record `Fees-1` fee:word derive copy forget", "amounts(..)"),
            ("import seller as Q", "Q.{amounts}"),
        ]:
            source = f"""{data}
fn fee():word => 7
pub family Pick(name, amounts)
  static for key in {selector}
    pub fn {{name}}():word => {{key}}()
instantiate Pick(probe, %s)
"""
            with self.subTest(data=data):
                run = dict(path="app.vive", entry="probe",
                           files={"seller.vive": "pub static table `Fees-1`\n  fee"})
                bought = request("run", source=source % "`Fees-1`", **run)
                self.assertEqual(bought["observation"]["result"], 7)
                with self.assertRaises(Diagnostic):
                    request("run", source=source % "Fees-1", **run)

    def test_imported_collection_labels_leave_caller_places_private(self):
        seller = """pub static table Fields
  balance
pub record Remote balance:word derive copy forget
pub family Issue(K,V)
  pub codes K = balance
  pub variant V = balance derive copy forget
pub fragment PutFields(place dst)
  expand Put(dst,Fields)
pub fragment Put(place dst,syntax items)
  static for key in items
    key = 7
  dst = 5
"""
        app = """import seller as s (Put,PutFields,Fields as Keys,Issue,Remote)
instantiate Issue(Book,Tags)
static table s
  balance
record Slots balance:word derive copy forget
variant Choices = balance derive copy forget
pub fn probe():word
  balance := 1
  out := 0
  expand %s
  return balance
"""
        def run(extra, source=seller):
            call = f"Put(out{extra})" if extra else "PutFields(out)"
            return request("run", path="app.vive", source=app % call,
                           files={"seller.vive": source}, entry="probe")["observation"]["result"]

        for extra in ("", ",Keys", ",s.Fields", ",Book", ",Tags"):
            with self.subTest(extra=extra), self.assertRaisesRegex(Diagnostic, "balance"):
                run(extra)
        for extra in (",[balance]", ",s", ",Slots(..)", ",Remote(..)", ",Choices"):
            with self.subTest(extra=extra):
                self.assertEqual(run(extra), 7)

        for body in ("static for key in items(..)\n    key = 7",
                     "static for rows in [items(..)]\n    static for key in rows\n      key = 7"):
            provider = seller.replace("static for key in items\n    key = 7", body)
            for extra in (",Slots", ",Remote"):
                with self.subTest(body=body, extra=extra), self.assertRaisesRegex(Diagnostic, "balance"):
                    run(extra, provider)

    def test_indexed_place_binding_precedes_fragment_edits(self):
        source = """pub fragment Put(%s dst,place i)
  i = 1
  dst = 7
pub fn probe(edit data:mutbytes):word
  index := 0
  expand Put(data[index],index)
  return 0
"""
        for mode, written in (("place", [7, 2]), ("syntax", [1, 7])):
            code = source % mode
            self.assertEqual(definition(code, "Put")["parameters"][0]["mode"], mode)
            run = request("run", path="test.vive", source=code, entry="probe", inputs=["hex:0102"])
            self.assertEqual(run["observation"], dict(status="ok", result=0, mutableBytes=[written]))

    def test_byte_input_is_a_pattern_value(self):
        source = """pub fragment Pick(place x,syntax key)
  match x
    key => return 3
  return 13
pub fn probe():word
  x:bytes := "A"
  expand Pick(x,%s)
"""
        self.assertEqual(result(source % '"_"'), 13)
        with self.assertRaisesRegex(Diagnostic, "write '_' directly"):
            result(source % "_")

    def test_a_selected_tag_can_share_a_refusal_marker(self):
        code = """pub variant Flag = else n:word | Other n:word derive copy forget
pub fragment Read(place box,syntax arm) local n item
  n := 3
  inject(box,arm,n)
  case(box,arm,item)?
  return item
pub fn probe():word
  let x:Flag
  expand Read(x,`else`)
"""
        self.assertEqual(result(code), 3)
