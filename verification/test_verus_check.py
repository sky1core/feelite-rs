# SPDX-License-Identifier: Apache-2.0
import tempfile
import unittest
from pathlib import Path

from verus_check import check_source, check_termination, check_vir, rust_code


class RustCodeTests(unittest.TestCase):
    def test_diagnostic_is_not_an_attribute(self):
        code = rust_code(
            '#[verifier::custom_err("try #[verifier::exec_allows_no_decreases_clause]")]'
            '\n#[verifier::exec_allows_no_decreases_clause] fn f() {}'
        )
        self.assertEqual(code.count("exec_allows_no_decreases_clause"), 1)
        self.assertIn("#[verifier::custom_err(", code)
        self.assertIn("\n#[verifier::exec_allows_no_decreases_clause]", code)

    def test_literals_do_not_hide_following_tokens(self):
        literals = [
            r'"escaped \" external_body"',
            r'"backslash \\"',
            r'r##"quote "# external_body"##',
            r'br#"external_body"#',
            r'cr#"external_body"#',
            r'b"external_body"',
            r'c"external_body"',
            "'\"'", r"'\''", r"'\\'", r"'\x22'", r"'\u{22}'", "b'\"'",
        ]
        for literal in literals:
            with self.subTest(literal=literal):
                code = rust_code(literal + "; #[verifier::external_body] fn f() {}")
                self.assertEqual(code.count("external_body"), 1)
                self.assertIn("#[verifier::external_body]", code)

    def test_lifetimes_raw_identifiers_and_attributes_remain(self):
        text = "fn f<'a>(x: &'a str) {} #[verifier::r#external_body] fn g() {}"
        self.assertEqual(rust_code(text), text)

    def test_nested_comments_and_newlines(self):
        text = '// "external_body"\n/* /* " */ external_body */\n#[verifier::external_body]'
        code = rust_code(text)
        self.assertEqual(len(code), len(text))
        self.assertEqual(code.count("\n"), text.count("\n"))
        self.assertEqual(code.count("external_body"), 1)

    def test_unterminated_noncode_fails_closed(self):
        for text in ('"unterminated', 'r##"unterminated"#', '/* outer /* inner */'):
            with self.subTest(text=text), self.assertRaises(SystemExit):
                rust_code(text)


class TerminationTests(unittest.TestCase):
    flags = ":exec_allows_no_decreases_clause false :exec_assume_termination false"

    def test_no_loop_has_no_loop_flag(self):
        check_termination(self.flags)
        check_termination(self.flags + " (> Loop :assume_termination false)")

    def test_pretty_printed_loop_layouts(self):
        # The pinned printer can wrap after '(' when a source path is long.
        check_termination(self.flags + """
            (> Loop :assume_termination false)
            (
                > Loop :assume_termination false)
            ( \t>\nLoop :assume_termination\nfalse)
        """)

    def test_true_missing_or_extra_flags_are_rejected(self):
        for vir in (
            "",
            self.flags + " (> Loop)",
            self.flags + " :assume_termination false",
            self.flags + " (> Loop :assume_termination true)",
            self.flags + " (\n > Loop)",
            self.flags + " (\n > Loop :assume_termination true)",
            self.flags.replace("false", "true", 1),
        ):
            with self.subTest(vir=vir), self.assertRaises(SystemExit):
                check_termination(vir)


class VirTests(unittest.TestCase):
    # The pinned printer can wrap after '(' and before ')'.
    layouts = ("", "\n  ")
    items = """
        (Function :name (Fun :path fixture::exec) :owning_module fixture :mode Exec)
        (Function :name (Fun :path fixture::spec) :owning_module fixture :mode Spec)
        (Datatype :name (Dt Path fixture::Type)
            :transparency (DatatypeTransparency WhenVisible fixture))
    """

    def check_layout(self, vir, layout):
        return check_vir(
            TerminationTests.flags + vir.replace("(", "(" + layout).replace(")", layout + ")"),
            "fixture::",
        )

    def test_all_items_and_spec_functions_survive_wrapping(self):
        for layout in self.layouts:
            with self.subTest(layout=layout):
                self.assertEqual(
                    self.check_layout(self.items, layout),
                    ({"fixture::exec", "fixture::spec", "fixture::Type"}, {"fixture::spec"}),
                )

    def test_wrapped_trusted_product_items_are_rejected(self):
        forbidden = (
            ("trusted crate specifications", ':proxy (@ "source.rs:1:1" fixture::proxy)'),
            ("trusted crate type", "(Datatype :name (Dt Path fixture::Opaque) "
             ":transparency (DatatypeTransparency Never))"),
            ("trait implementation", "(trait_impl fixture::impl&%0 untrusted::Trait)"),
        )
        for layout in self.layouts:
            for reason, item in forbidden:
                with self.subTest(layout=layout, item=item), self.assertRaisesRegex(SystemExit, reason):
                    self.check_layout(self.items + item, layout)

    def test_wrapped_allowed_traits_and_external_types_remain_allowed(self):
        allowed = """
            (trait_impl fixture::impl&%0 core::clone::Clone)
            (trait_impl fixture::closure%0::impl_fndef&%FnOnce core::ops::function::FnOnce)
            (Datatype :name (Dt Path vstd::External)
                :transparency (DatatypeTransparency Never))
        """
        for layout in self.layouts:
            with self.subTest(layout=layout):
                self.check_layout(self.items + allowed, layout)


class SourceTests(unittest.TestCase):
    def setUp(self):
        self.directory = tempfile.TemporaryDirectory()
        self.addCleanup(self.directory.cleanup)
        self.root = Path(self.directory.name).resolve()
        self.host = self.root / "core/src/eval/regex/unicode_tables.rs"
        self.host.parent.mkdir(parents=True)
        self.data = self.host.with_name("unicode_tables_data.rs")
        self.data.write_text("static DATA: &[u32] = &[0];\n")
        self.statement = 'include!("unicode_tables_data.rs");'
        self.host.write_text("// data\n" + self.statement + "\n")
        self.sources = {self.host, self.data}

    def check_all(self):
        for source in self.sources:
            check_source(source, self.sources, self.root, "feelite")

    def test_fixed_data_include_and_target_are_checked(self):
        self.check_all()
        self.data.write_text("#[verus::internal(spec)] fn hidden() {}")
        with self.assertRaises(SystemExit):
            self.check_all()

    def test_include_requires_recorded_target(self):
        with self.assertRaises(SystemExit):
            check_source(self.host, {self.host}, self.root, "feelite")

    def test_conditional_duplicate_or_different_include_is_rejected(self):
        for text in (
            "#[cfg(verus_keep_ghost)]\n" + self.statement,
            self.statement + "\n" + self.statement,
            'include!("other.rs");',
            'include!(concat!("unicode_tables", "_data.rs"));',
        ):
            with self.subTest(text=text), self.assertRaises(SystemExit):
                self.host.write_text(text)
                self.check_all()

    def test_data_include_exception_does_not_apply_to_other_sources(self):
        self.data.write_text(self.statement)
        with self.assertRaises(SystemExit):
            self.check_all()
        with self.assertRaises(SystemExit):
            check_source(self.host, self.sources, self.root, "feelite_decnum")

    def test_only_tokens_activate_source_restrictions(self):
        self.data.write_text('// include internal rustc_ verus_only\nconst S: &str = "internal";')
        self.check_all()
        for text in (
            "#[cfg(verus_only)] fn f() {}",
            "#[cfg(verus_keep_ghost_body)] fn f() {}",
            "#[verus::internal(spec)] fn f() {}",
            '#[rustc_diagnostic_item = "f"] fn f() {}',
        ):
            with self.subTest(text=text), self.assertRaises(SystemExit):
                self.data.write_text(text)
                self.check_all()


if __name__ == "__main__":
    unittest.main()
