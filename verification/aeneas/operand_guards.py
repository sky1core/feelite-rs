# SPDX-License-Identifier: Apache-2.0
import json


def require(condition, source):
    if not condition:
        raise ValueError(f"Unexpected operate_binary {source}")


def steps(block):
    return [s["kind"] for s in block["statements"]
            if not {"Borrowck", "StorageLive", "StorageDead", "Nop"}.intersection(s["kind"])]


def read_pairs(llbc):
    crate = json.loads(llbc.read_bytes())["translated"]
    path = [{"Ident": [s, 0]} for s in ("feelite", "eval", "operate_binary")]
    fn, = (f for f in crate["fun_decls"] if f and f["item_meta"]["name"] == path)
    body = fn["body"]["Structured"]
    args = body["locals"]
    require(args["arg_count"] == 5 and
            [v["name"] for v in args["locals"][1:6]] == ["state", "span", "op", "left", "right"],
            "arguments")
    compatible, = (v["index"] for v in args["locals"] if v["name"] == "compatible")
    constants = {}

    def constant(item):
        if "Value" in item:
            index, term = item["Value"]
            require(index not in constants, "constant id")
            constants[index] = term["kind"]
            return term["kind"]
        return constants[item["Deduplicated"]]

    def cases(switch, typename):
        names = {}
        for term, branch in switch["data"]["branches"]:
            ref, index = constant(term)["Discriminant"]
            decl = crate["type_decls"][ref["id"]]
            require(decl["item_meta"]["name"][-1] == {"Ident": [typename, 0]}, "enum type")
            variant = decl["kind"]["Enum"][index]
            require(variant["id"] == index and variant["name"] not in names, "variant")
            names[variant["name"]] = branch
        return names

    def flag(block, expected):
        statement, = steps(block)
        dest, value = statement["Assign"]
        operand, _ = value["Use"]
        require(constant(operand["Const"]) == {"Bool": expected}, "match result")
        return dest["kind"]["Local"]

    def split(switch):
        data = switch["data"]
        (item, no), = data["branches"]
        require(constant(item) == {"Bool": False} and data["fallback"] == 0 and no == 1,
                "boolean branch")
        return data["scrutinee"]["Value"]["Move"]["kind"]["Local"], switch["branches"]

    def plus_test(block, result):
        lhs, const, rhs, invocation, _ = steps(block)
        left, operator = lhs["Assign"]
        ptr, read = const["Assign"]
        right, operand = rhs["Assign"]
        source, deref = operand["Ref"]["place"]["kind"]["Projection"]
        require(operator["Ref"]["place"]["kind"] == {"Local": 3} and deref == "Deref"
                and source["kind"] == ptr["kind"], "comparison operands")
        glob = crate["global_decls"][read["Use"][0]["Read"]["kind"]["Global"]["id"]]
        init, args = glob["value"]["Value"][1]["kind"]["Call"]
        construct, borrow, ret = steps(crate["fun_decls"][init["kind"]["Fun"]]["body"]["Structured"]["body"])
        temp, init_value = construct["Assign"]
        tag, fields = init_value["Aggregate"]
        ref, variant, _ = tag["Adt"]
        dest, ref_to = borrow["Assign"]
        require(not args and not fields and ret == "Return" and dest["kind"] == {"Local": 0}
                and ref_to["Ref"]["place"]["kind"] == temp["kind"]
                and ref["id"] == op_type and variant == plus_index, "Plus constant")
        call = invocation["Call"]
        resolved = call["call"]["func"]["Regular"]["kind"]["Fun"]
        name = crate["fun_decls"][resolved]["item_meta"]["name"]
        require(name[-1] == {"Ident": ["eq", 0]}
                and [a["Move"]["kind"] for a in call["call"]["args"]] == [left["kind"], right["kind"]]
                and call["dest"]["kind"] == {"Local": result}, "comparison")

    def pair(switch, operands):
        names = []
        rejects = []
        for field in (0, 1):
            arg, deref = switch["data"]["scrutinee"]["Discriminant"]["kind"]["Projection"]
            base, projection = arg["kind"]["Projection"]
            require(deref == "Deref" and base["kind"] == {"Local": operands}
                    and projection == {"Field": [None, field]}, "tuple projection")
            tags = cases(switch, "Value")
            require(tags and set(tags.values()) == {0} and switch["data"]["fallback"] == 1,
                    "value arms")
            names.append(tuple(tags))
            accept, reject = switch["branches"]
            rejects.append(reject)
            if field == 0:
                inner, = steps(accept)
                switch = inner["Switch"]
        result = flag(accept, True)
        require(all(flag(no, False) == result for no in reversed(rejects)), "value result variable")
        return tuple(names), result

    op, = (s["Switch"] for s in steps(body["body"]) if "Switch" in s)
    require(op["data"]["scrutinee"]["Discriminant"]["kind"] == {"Local": 3}, "operator")
    branches = cases(op, "Op")
    op_id, = (d for d in crate["type_decls"] if d and d["item_meta"]["name"] ==
              [{"Ident": [s, 0]} for s in ("feelite", "syntax", "ast", "Op")])
    op_type = op_id["def_id"]
    plus_index, = (v["id"] for v in op_id["kind"]["Enum"] if v["name"] == "Plus")
    pairs = set()
    for name in ("Plus", "Minus", "Multiply", "Divide", "Power"):
        arm = steps(op["branches"][branches[name]])
        pos = next(i for i, s in enumerate(arm) if "Switch" in s)
        first, second, tuple_init = arm[pos - 3:pos]
        dest, value = tuple_init["Assign"]
        _, parts = value["Aggregate"]
        require(len(parts) == 2, "tuple length")
        for init, var, part in zip((first, second), (4, 5), parts):
            temp, ref = init["Assign"]
            require(ref["Ref"]["place"]["kind"] == {"Local": var} and
                    temp["kind"] == part["Move"]["kind"], "operand")
        operands = dest["kind"]["Local"]
        numeric, out = pair(arm[pos]["Switch"], operands)
        condition, (yes, other) = split(arm[pos + 1]["Switch"])
        require(condition == out and flag(yes, True) == compatible, "numeric match")
        equality, (text, no) = split(steps(other)[-1]["Switch"])
        plus_test(other, equality)
        match, = steps(text)
        strings, result = pair(match["Switch"], operands)
        require(result == compatible and flag(no, False) == compatible, "string match")
        pairs.add((numeric, strings))
    shared, = pairs
    return shared
