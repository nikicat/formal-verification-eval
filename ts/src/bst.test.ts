// The BST's property (`bst.check.ts`), with both kinds of keys.
import { test } from "node:test";
import fc from "fast-check";
import * as impl from "./bst.ts";
import { anyKey, bstCorrect, smallKey } from "./bst.check.ts";

test("inserts keep a search tree with the inserted keys (any keys)", () => fc.assert(bstCorrect(impl, anyKey)));

test("inserts keep a search tree with the inserted keys (small keys)", () => fc.assert(bstCorrect(impl, smallKey)));
